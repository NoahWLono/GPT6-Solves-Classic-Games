"""Exact checker and cube policy oracle for single-win non-contact races."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
import lzma
from query import parse, active
from races import S,RANK,limits,ROLLS
from rules import side,plays


class Race:
    def __init__(self,path):
        with lzma.open(path) as f:
            self.data=f.read()
        self.offset=limits()
        if len(self.data)!=self.offset[-1]*96:
            raise ValueError("bad size")

    @lru_cache(None)
    def row(self,x,y):
        if not x or not y or max(x)+max(y)>24:
            raise ValueError("need a live non-contact pair")
        i,j=RANK[x],RANK[y]
        off=96*(self.offset[i-1]+j-1)
        return tuple(Q(2*int.from_bytes(self.data[k:k+24],'little'),S)-1
                     for k in range(off,off+96,24))

    def choices(self,x,y,roll,r):
        self.row(x,y)
        swap=[0,3,2,1][r]
        opts={}
        for tr,(a,b) in plays((side(*x),side(*y)),roll):
            opts[tr]=Q(1) if a[0]==15 else -self.row(active(b),active(a))[swap]
        return opts

    def decision(self,x,y,r):
        roll=sum((1+(d!=e))*max(self.choices(x,y,(d,e),r).values()) for d,e in ROLLS)/36
        v=self.row(x,y)
        if r<2:
            return v[r],roll,'roll',None
        take=2*v[1]
        offer=min(Q(1),take)
        return v[r],roll,'double' if offer>roll else 'roll','take' if take<=1 else 'pass'


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('x')
    ap.add_argument('y')
    ap.add_argument('--cube',choices=['off','theirs','center','ours'],default='center')
    ap.add_argument('--dice',type=int,nargs=2)
    args=ap.parse_args()
    x,y=map(parse,(args.x,args.y))
    r=['off','theirs','center','ours'].index(args.cube)
    race=Race('certs/races.xz')
    v,roll,act,response=race.decision(x,y,r)
    print('pre-roll equity',v,'roll equity',roll,'choose',act,'response if offered',response)
    if args.dice:
        vals=race.choices(x,y,tuple(args.dice),r)
        print('best traces',*[tr for tr in vals if vals[tr]==max(vals.values())])
