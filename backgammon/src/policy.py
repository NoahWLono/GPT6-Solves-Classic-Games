"""Exactly optimal cubeless plays certified by check_lift.

The action uses the original upper endpoints and the smallest successor
index. Auxiliary refinements prove that tie break valid without needing
to load them at play time. Include them to sharpen reported values.
"""
import argparse
from contextlib import closing
from fractions import Fraction as Q
import lzma
from math import comb
import mmap
from pathlib import Path
import struct

from query import active, encode, parse
from rules import side, plays, consistent, multiplier
from verify import ROLLS

S=2**56
D=36**10


class Policy:
    def __init__(self,n,raw,mode='contact',refinements=None):
        if mode not in ('single','contact') or n not in (1,2,3):
            raise ValueError('expected contact or single, n in 1..3')
        self.n=n
        self.mode=mode
        self.m=comb(n+25,n)
        if Path(raw).stat().st_size!=16*self.m*self.m:
            raise ValueError('table length')
        self.refined={}
        if refinements:
            with lzma.open(refinements,'rt') as src:
                self.refined=dict(tuple(map(int,line.split())) for line in src)
        with open(raw,'rb') as f:
            self.db=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
        for i in range(3):
            x= -S*(1 if mode=='single' else i+1)
            if self.base(i)!=(x,x):
                self.close()
                raise ValueError('wrong scoring mode')

    def close(self):
        self.db.close()

    def base(self,i):
        return struct.unpack_from('<qq',self.db,i*16)

    def value(self,i):
        l,u=self.base(i)
        if i in self.refined:
            x=Q(l*D+self.refined[i],S*D)
            return x,x
        return Q(l,S),Q(u,S)

    def index(self,x,y):
        a,b=side(*x,n=self.n),side(*y,n=self.n)
        if not x or not y or not consistent((a,b),self.n):
            raise ValueError('two live disjoint sides required')
        return self.m*encode(x,self.n)+encode(y,self.n)

    def endpoints(self,x,y,dice):
        self.index(x,y)
        board=(side(*x,n=self.n),side(*y,n=self.n))
        result={}
        for tr,(s,t) in plays(board,dice):
            if s[0]==self.n:
                # The three sentinel IDs have identical values in single mode.
                idx=multiplier(t)-1
            else:
                idx=self.m*encode(active(t),self.n)+encode(active(s),self.n)
            result.setdefault(idx,tr)
        return result

    def choice(self,x,y,dice):
        legal=self.endpoints(x,y,dice)
        idx=min(legal,key=lambda i:(self.base(i)[1],i))
        lo,hi=self.value(idx)
        return idx,legal[idx],(-hi,-lo)

    def opening(self):
        if self.mode!='contact':
            raise ValueError('no fresh opening in a last-checker subgame')
        start=tuple(range(25-self.n,25))
        rows=[self.choice(start,start,r)[2] for r in ROLLS if r[0]!=r[1]]
        return tuple(sum(v[i] for v in rows)/15 for i in (0,1))


def trace_text(tr):
    return ' '.join(f'{p.source}/{p.target}({p.die})' for p in tr) or 'dance'


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('mode',choices=('contact','single'))
    p.add_argument('n',type=int,choices=(1,2,3))
    p.add_argument('roller',nargs='?')
    p.add_argument('other',nargs='?')
    p.add_argument('--raw')
    p.add_argument('--dice',nargs=2,type=int)
    p.add_argument('--opening',action='store_true')
    a=p.parse_args()
    name=f'{a.mode}{a.n}'
    raw=a.raw or f'build/{name}.audit'
    with closing(Policy(a.n,raw,a.mode,f'certs/lift-{name}.xz')) as db:
        if a.opening:
            print('conditional on winning the opening toss',*db.opening())
            if a.dice and a.dice[0]==a.dice[1]:
                p.error('equal opening dice require a reroll')
            x=y=tuple(range(25-a.n,25))
        elif a.roller and a.other:
            x,y=parse(a.roller),parse(a.other)
            print('roller equity',*db.value(db.index(x,y)))
        else:
            p.error('supply two live sides or --opening')
        for dice in ([tuple(a.dice)] if a.dice else ROLLS):
            if a.opening and dice[0]==dice[1]:
                continue
            idx,tr,v=db.choice(x,y,dice)
            print(*dice,'play',trace_text(tr),'successor',idx,'roller equity',*v)
