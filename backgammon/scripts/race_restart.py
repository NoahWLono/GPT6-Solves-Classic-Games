"""Rebuild and resume a small race frontier through two different cuts."""
from pathlib import Path
from tempfile import TemporaryDirectory
from subprocess import run,PIPE


def solve(prefix,*args,fail=False):
    r=run(['build/race_sweep','3',prefix,'dump',*args],stdout=PIPE,stderr=PIPE)
    if fail:
        if r.returncode==0 or b'checkpoint integrity' not in r.stderr:
            raise ValueError('bad checkpoint accepted or wrong reason')
    elif r.returncode:
        raise RuntimeError(r.stderr)


def compare(one,two):
    with open(one,'rb') as f, open(two,'rb') as g:
        while True:
            x=f.read(1<<20)
            if x!=g.read(1<<20):raise ValueError('rebuild mismatch')
            if not x:break


with TemporaryDirectory(dir='build') as tmp:
    a=Path(tmp)/'clean'
    b=Path(tmp)/'resumed'
    solve(a)
    solve(b,'stop=80')
    with b.with_suffix('.rows').open('ab') as f:f.write(b'partial data')
    solve(b,'resume','stop=224')
    with b.with_suffix('.full').open('ab') as f:f.write(b'uncommitted suffix')
    solve(b,'resume')
    for name in ('.rows','.full'):
        compare(a.with_suffix(name),b.with_suffix(name))
    compare(a.with_suffix('.rows'),'certs/sweep3.rows')
    h=b.with_suffix('.state')
    with h.open('r+b') as f:
        f.seek(-88,2);v=f.read(1)[0];f.seek(-1,1);f.write(bytes([v^1]))
    solve(b,'resume',fail=True)
print('two race restarts matched the uninterrupted sweep, corrupt frontier rejected')
