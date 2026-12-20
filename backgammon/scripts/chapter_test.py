"""Exercise independent replay, checkpoint generations and policy extraction."""
from contextlib import closing
from pathlib import Path
from struct import pack
import subprocess
import os
import tempfile

from chapters import compile_plan
from score_query import Scores,S
from chapters_oracle import compare


def run(*cmd,bad=None,threads='1'):
    p=subprocess.run(cmd,capture_output=True,text=True,env={**os.environ,'OMP_NUM_THREADS':threads})
    if bad is None and p.returncode:
        raise RuntimeError((cmd,p.stderr[-500:]))
    if bad is not None and (not p.returncode or bad not in p.stderr):
        raise RuntimeError(('failed corruption check',cmd,p.stderr[-300:]))


def test(path):
    plan=path/'plan'
    plan.write_text(compile_plan(1,'match',5))
    run('build/chapters',path)
    run('build/check_chapters',path)
    compare(path)
    old={k:k.read_bytes() for k in path.glob('v*')}
    run('build/chapters',path,'stop=4')
    (path/'v12').write_bytes(b'stale')
    run('build/chapters',path,'resume',threads='2')
    if any(k.read_bytes()!=v for k,v in old.items()):raise ValueError('restart or threads')
    saved=plan.read_text()
    plan.write_text(saved.replace('1 1 -1 -1 -1 0\n','1 1 -1 -1 0 0\n',1))
    run('build/chapters',path,'resume',bad='cursor or plan')
    run('build/check_chapters',path,bad='terminal or opening')
    plan.write_text(saved)
    with (path/'v1').open('r+b') as f:
        f.seek(16*27)
        f.write(pack('<qq',-S,-S))
    run('build/check_chapters',path,bad='Bellman')
    plan.write_text(compile_plan(1,'money',64))
    run('build/chapters',path)
    run('build/check_chapters',path,'exact')
    compare(path)
    plan.write_text(compile_plan(2,'match',2))
    run('build/chapters',path)
    run('build/check_chapters',path,'exact')
    with closing(Scores(path)) as t:
        t1=t.ids[2,1,0,1,0]; t2=t.ids[2,1,1,1,0]
        if t.price(t1,t.index((6,),(6,))) is not None:raise ValueError('Crawford')
        if t.fresh(t1)!=(-8444579717313682,-8444579717313603):
            raise ValueError('Crawford opening sign')
        if t.decision(t2,(6,),(6,))[0]!='double':raise ValueError('post-Crawford')
        if t.choice(t2,(25,),(1,1),(1,1))[:2]!=(t.index((1,1),(25,)),()):
            raise ValueError('dance')
    print('checkpoint generation, threading, corruption, opening, Crawford and forced pass checked')


if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir='build') as folder:test(Path(folder))
