"""Download and verify selected large, derived data from the repository archive.

Reads require GitHub CLI with release access. Upload is an explicit maintainer
operation. Never overwrites a release asset. No secrets are stored here.
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import tempfile
import time

REPO='NoahWLono/GPT6-Solves-Classic-Games'
TAG='doublesix-wip-2026-12-20'
CHUNK=256*2**20
KNOWN=('b15.dsc','race4.bin.xz','c15.dsc','center15.dsc','jacoby15.dsc','jacoby15.delta.dsc')


def sha(data):
    return hashlib.sha256(data).hexdigest()


def listing():
    out=subprocess.check_output(['gh','api',f'repos/{REPO}/releases/tags/{TAG}'])
    return {x['name']:(x['size'],x['digest'],x['state']) for x in json.loads(out)['assets']}


def index(path):
    h=hashlib.sha256()
    chunks=[]
    with path.open('rb') as f:
        while data:=f.read(CHUNK):
            h.update(data)
            chunks.append({'name':f'{path.name}.part{len(chunks):03d}',
                           'bytes':len(data),'sha256':sha(data)})
    if not chunks: raise ValueError('empty file')
    return {'name':path.name,'bytes':path.stat().st_size,'sha256':h.hexdigest(),'parts':chunks}


def validate(item,remote):
    name=item['name']
    target=(item['bytes'],'sha256:'+item['sha256'],'uploaded')
    if remote.get(name)!=target:
        raise ValueError(f'{name} remote mismatch {remote.get(name)} vs {target}')


def upload(path,record):
    actual=index(path)
    if record.exists() and json.loads(record.read_text())!=actual:
        raise ValueError('archive changed, keep the original manifest')
    present=listing()
    with path.open('rb') as source, tempfile.TemporaryDirectory(dir='build') as staging:
        for item in actual['parts']:
            name=item['name']
            out=Path(staging)/name
            data=source.read(item['bytes'])
            if sha(data)!=item['sha256']: raise ValueError('source changed')
            if name not in present:
                out.write_bytes(data)
                for retry in range(4):
                    if retry: time.sleep(2**retry)
                    rc=subprocess.run(['gh','release','upload',TAG,'-R',REPO,str(out)])
                    present=listing()
                    if name in present or rc.returncode==0: break
                out.unlink()
            validate(item,present)
            print('verified',name,item['bytes'],flush=True)
    check=listing()
    for item in actual['parts']: validate(item,check)
    record.write_text(json.dumps(actual,indent=2)+'\n')
    print('complete',actual['name'],actual['bytes'],actual['sha256'],flush=True)


def download(path,record):
    data=json.loads(record.read_text())
    if data['name']!=path.name or path.exists(): raise ValueError('name mismatch or output already exists')
    # Partial verified chunks survive interruption.
    tmp=path.with_suffix(path.suffix+'.partial')
    offset=0
    with tmp.open('a+b') as output,tempfile.TemporaryDirectory(dir='build') as staging:
        for i,item in enumerate(data['parts']):
            name=f'{path.name}.part{i:03d}'
            if name!=item['name']:raise ValueError('malformed manifest')
            output.seek(offset)
            block=output.read(item['bytes'])
            if sha(block)!=item['sha256']:
                output.truncate(offset)
                subprocess.run(['gh','release','download',TAG,'-R',REPO,'--pattern',name,
                                '--dir',staging],check=True)
                piece=Path(staging)/name
                block=piece.read_bytes()
                piece.unlink()
                if sha(block)!=item['sha256'] or len(block)!=item['bytes']:
                    raise ValueError(f'bad part {name}')
                output.write(block)
            offset+=len(block)
            print('verified',name,flush=True)
        output.truncate(offset)
    if not (tmp.stat().st_size==data['bytes'] and
            index(tmp)['sha256']==data['sha256']):raise ValueError('bad database')
    tmp.replace(path)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('mode',choices=['download','check','upload'])
    ap.add_argument('archive',choices=KNOWN)
    ap.add_argument('--folder',default='build')
    a=ap.parse_args()
    Path('build').mkdir(exist_ok=True)
    target=Path(a.folder)/a.archive
    record=Path('certs')/(a.archive+'.json')
    if a.mode=='check':
        remote=listing()
        for item in json.loads(record.read_text())['parts']:
            validate(item,remote)
        print('remote digests match',a.archive)
    elif a.mode=='download':download(target,record)
    else:upload(target,record)
