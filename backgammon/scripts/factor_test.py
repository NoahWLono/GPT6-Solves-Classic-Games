"""Matrix-free tests against graph evaluation, direct rules and intentional faults."""
from contextlib import closing
from fractions import Fraction
from pathlib import Path
from itertools import combinations_with_replacement
from random import Random
import os
import struct
import subprocess
import tempfile

from factor_query import PackedPolicy,priority
from policy import Policy
from rules import consistent,side
from verify import ROLLS


def run(*cmd,bad=None,threads=1):
    result=subprocess.run(list(map(str,cmd)),capture_output=True,text=True,
                          env={**os.environ,'OMP_NUM_THREADS':str(threads)})
    if bad is None and result.returncode:
        raise RuntimeError((cmd,result.stdout[-300:],result.stderr[-500:]))
    if bad is not None and (not result.returncode or bad not in result.stderr):
        raise RuntimeError(('fault accepted',cmd,bad,result.stdout[-300:],result.stderr[-500:]))
    return result.stdout


def compare(raw,base,step):
    grid=Path(str(base)+'.last').read_bytes()
    width=351
    sides=sorted(combinations_with_replacement(range(26),2),key=lambda s:s[::-1])
    y=struct.unpack_from('<8Q',grid)
    if y[3]!=step:raise ValueError('step')
    i=0
    for a in range(1,width):
        for b in range(1,width):
            lower,upper=struct.unpack_from('<qq',raw,16*(a*width+b))
            if any(x and y and x+y==25 for x in sides[a] for y in sides[b]):continue
            value=struct.unpack_from('<Q',grid,64+8*i)[0]-y[5]
            if value!=(lower,upper)[step%2]:
                raise ValueError((a,b,step,value,lower,upper))
            i+=1
    if i!=106552:raise ValueError('coverage')
    return i


def scratch(folder,late):
    def at(name):return str(folder/name)
    sw=['late'] if late else []
    raw=at('reference')
    first=at('one')
    second=at('two')
    if late:
        # The graph solver starts at ±3 even in single mode unless seeded.
        tick=2**56
        with open(raw,'wb') as f:
            f.write(3*struct.pack('<qq',-tick,-tick))
            f.write((351**2-3)*struct.pack('<qq',-tick,tick))
    run('build/contact',2,raw,9,*(['single','resume'] if late else []))
    run('build/factor_wide',2,first,9,*sw,'every=4')
    n=compare(Path(raw).read_bytes(),first,9)
    for k in (8,9):
        run('build/factor_wide',2,second,13-k,*sw,'from='+first+('.prev' if k==8 else '.last'),threads=2)
        run('build/factor_wide',2,at('fresh'),13,*sw)
        for ext in ['last','prev']:
            if Path(second+'.'+ext).read_bytes()!=Path(at('fresh.'+ext)).read_bytes():
                raise ValueError('wide restart')
    run('build/factor',2,first,12,*sw,'every=5')
    run('build/factor',2,second,2,*sw,'from='+first+'.save',threads=2)
    for ext in ['last','prev']:
        if Path(second+'.'+ext).read_bytes()!=Path(first+'.'+ext).read_bytes():
            raise ValueError('narrow restart')
    run('build/check_factor',2,first,*sw)
    run('build/factor_wide',2,second,236,*sw,'from='+first+'.last','coarse',threads=2)
    run('build/check_factor_wide',2,second,*sw,'flags='+second+'.flags')
    run('build/factor_refine',2,second,second+'.flags',second+'.delta',*sw)
    run('build/check_factor_wide',2,second,*sw,'proof='+second+'.delta')
    Path(at('none')).write_text('')
    run('build/check_factor_wide',2,second,*sw,'proof='+at('none'),bad='incomplete sparse proof')
    correction=Path(second+'.delta').read_text().splitlines()[0].split()
    Path(at('fake')).write_text(f'{correction[0]} {2**127}\n')
    run('build/check_factor_wide',2,second,*sw,'proof='+at('fake'),bad='outside enclosure')
    run('build/check_factor_wide',2,second,*([] if sw else ['late']),bad='header')
    run('build/contact',2,raw,260,*(['single'] if late else []))
    mode='single' if late else 'contact'
    with closing(PackedPolicy(second)) as grid,closing(Policy(2,raw,mode)) as ref:
        rng=Random(9)
        i=0
        for a in range(1,351):
            for b in range(1,351):
                idx=a*351+b
                x,y=grid.sides[a],grid.sides[b]
                if any(p and q and p+q==25 for p in x for q in y):continue
                if grid.location(idx)!=i:raise ValueError('packed rank')
                i+=1
                l,r=ref.base(idx)
                x0,x1=grid.base(idx)
                if x0>r or x1<l:raise ValueError('disjoint intervals')
        if i!=n:raise ValueError('bad count')
        for j in range(100):
            x,y=(tuple(t for t in row if t) for row in rng.sample(grid.sides[1:],2))
            if not consistent((side(*x,n=2),side(*y,n=2)),2):continue
            for d in ROLLS:
                k,_,u=grid.choice(x,y,d)
                if any(u[0]<-grid.value(t)[0] for t in grid.endpoints(x,y,d) if t!=k):
                    raise ValueError('decision not proved')
        if priority(Fraction(2),3,0)<priority(Fraction(2),2,1):raise ValueError('unsafe tie')
    with open(second+'.last','r+b') as f:
        f.seek(64);f.write(struct.pack('<Q',1))
    run('build/check_factor_wide',2,second,*sw,bad='replay mismatch')
    with open(second+'.prev','ab') as f:f.write(b'?')
    run('build/check_factor_wide',2,second,*sw,bad='grid length')
    print(mode,n,'prices, ranks, paths, both restart parities, threads and negative tests passed')


if __name__=='__main__':
    with tempfile.TemporaryDirectory(dir='build') as folder:
        for late in (False,True):scratch(Path(folder),late)
