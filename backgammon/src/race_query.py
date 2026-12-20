"""Exact checker and cube policy oracle for single-win non-contact races."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
import lzma
from math import comb
import mmap
from query import parse, active, encode
from verify import ROLLS
from rules import side,plays


class Race:
    def __init__(self,path,n=3):
        if n not in (3,4,6):
            raise ValueError('the race certificates support three or four left, or six at home')
        self.n=n
        self.scale=36**(49 if n==4 else 37)
        self.field=32 if n==4 else 24
        if str(path).endswith('.xz'):
            with lzma.open(path) as f:
                self.data=f.read()
        else:
            with open(path,'rb') as f:
                self.data=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
        self.first=[0]
        for p in range(1,24):
            self.first.append(self.first[-1]+comb(p+n-1,n-1)*(comb(24-p+n,n)-1))
        if n==6:self.first=[0,923**2]
        if len(self.data)!=self.first[-1]*4*self.field:
            raise ValueError("bad size")

    def close(self):
        self.row.cache_clear()
        if isinstance(self.data,mmap.mmap):
            self.data.close()

    @lru_cache(4096)
    def row(self,x,y):
        n=self.n
        if (not x or not y or len(x)>n or len(y)>n or min(x+y)<1 or
            max(x)+max(y)>24):
            raise ValueError("need a live non-contact pair in the database")
        p=max(x)
        row=encode(x,n)-comb(p-1+n,n)
        if n==6:
            if max(x+y)>6:raise ValueError("six-checker file requires both sides home")
            off=4*self.field*((encode(x,n)-1)*923+encode(y,n)-1)
        else:
            off=4*self.field*(self.first[p-1]+row*(comb(24-p+n,n)-1)+encode(y,n)-1)
        return tuple(Q(2*int.from_bytes(self.data[k:k+self.field],'little'),self.scale)-1
                     for k in range(off,off+4*self.field,self.field))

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
    modes=ap.add_mutually_exclusive_group()
    modes.add_argument('--home-six',action='store_true')
    modes.add_argument('--four',help='path to raw exact 4-left file')
    args=ap.parse_args()
    x,y=map(parse,(args.x,args.y))
    r=['off','theirs','center','ours'].index(args.cube)
    race=Race('certs/home6.xz',6) if args.home_six else Race(args.four,4) if args.four else Race('certs/races.xz')
    v,roll,act,response=race.decision(x,y,r)
    print('pre-roll equity',v,'roll equity',roll,'choose',act,'response if offered',response)
    if args.dice:
        vals=race.choices(x,y,tuple(args.dice),r)
        print('best traces',*[tr for tr in vals if vals[tr]==max(vals.values())])
    race.close()
