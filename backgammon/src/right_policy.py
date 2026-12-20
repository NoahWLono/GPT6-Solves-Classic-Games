"""Query a checked DSR1 owned pair, optionally with a DSC1 centered pair.

Always run the interval, drift and exact decision checks before using a
table. This reader is a policy consumer, not a certificate checker.
"""
from argparse import ArgumentParser
from contextlib import closing
from fractions import Fraction
from functools import lru_cache
from math import comb
import mmap
from pathlib import Path
import struct

from factor_query import D, S, RowIndex, priority
from policy import trace_text
from query import parse
from verify import ROLLS

UNIT=S*D


def label(v):
    return '['+', '.join(str(Fraction(z,UNIT)) for z in v)+']'


class Rights(RowIndex):
    def __init__(self,owner,center=None):
        self.buffers=[]
        self.center=None
        try:
            self.pair(owner,False)
            self.make_index(self.live)
            self.owned_points=self.read_points(owner,False)
            if center is not None:
                self.pair(center,True)
                self.center_points=self.read_points(center,True)
        except BaseException:
            self.close()
            raise

    def pair(self,base,center):
        for j,suffix in enumerate(('.last','.prev')):
            with open(str(base)+suffix,'rb') as f:
                buf=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
            self.buffers.append(buf)
            magic,n,late,k,q,m,live,r=struct.unpack_from('<8Q',buf)
            if not (1<=n<=4 and late in (0,1) and q==S and m==comb(n+25,n)
                    and k>0 and k%2==j and len(buf)==64+8*live*(1 if center else 2)):
                raise ValueError('bad wide pair')
            if center:
                if magic!=0x31435344 or r not in (2,3):raise ValueError('center type')
                if not j:self.center=r
                if self.center!=r:raise ValueError('center mismatch')
            else:
                if magic!=0x31525344 or r!=0:raise ValueError('owner type')
                if not j:
                    self.n,self.late,self.m,self.live=n,late,m,live
                    self.mode='single' if late else 'contact'
                    self.bias=(1 if late else 3)*S+1
            if not j:step=k
            if (self.n,self.late,self.m,self.live,step)!=(n,late,m,live,k+j):
                raise ValueError('inconsistent pair')

    @staticmethod
    def read_points(base,center):
        points={}
        with Path(str(base)+'.points').open() as f:
            for line in f:
                k,d=map(int,line.split())
                if k<0 or (k%4>=2 and not center) or d<0 or k in points:
                    raise ValueError('malformed point')
                points[k]=d
        return points

    def close(self):
        self.raw.cache_clear()
        for b in self.buffers:b.close()

    @lru_cache(maxsize=4096)
    def raw(self,r,k):
        if r not in (0,1) and (r is None or r!=self.center):raise ValueError('right unavailable')
        if 0<=k<3:
            return (-UNIT*(1 if self.late or r==3 else k+1),)*2
        off=64+8*(self.location(k)+(self.live if r==1 else 0))
        j=0 if r<2 else 2
        l,h=(struct.unpack_from('<Q',b,off)[0]-self.bias for b in self.buffers[j:j+2])
        if not -self.bias<l<=h<self.bias:raise ValueError('price range')
        x,y=divmod(k,self.m)
        if self.late or r==3 or self.sides[x][0]==0:l=max(l,-S)
        if self.late or r==3 or self.sides[y][0]==0:h=min(h,S)
        if l>h:raise ValueError('price clip')
        return l*D,h*D

    def price(self,r,k,proof=None):
        # A center proof may derive its own A points independently.
        if proof is None:proof=r
        d=(self.owned_points if proof<2 else self.center_points).get(4*k+r)
        l,h=self.raw(r,k)
        if d is None:return l,h
        if d>h-l:raise ValueError('bad correction')
        return l+d,l+d

    def choice(self,r,x,y,dice):
        moves=self.endpoints(x,y,dice)
        b=1-r if r<2 else r
        prices={k:self.price(b,k,r) for k in moves}
        k=min(moves,key=lambda z:priority(prices[z][1],self.raw(b,z)[1],z))
        # Take extrema independently to enclose the best price even on overlaps.
        return k,moves[k],tuple(-min(v[j] for v in prices.values()) for j in (1,0))

    def roll(self,r,x,y,opening=False):
        rows=[(1+(d!=e),self.choice(r,x,y,(d,e))[2])
              for d,e in ROLLS if not opening or d!=e]
        return tuple(Fraction(sum(w*v[j] for w,v in rows),sum(w for w,_ in rows)) for j in (0,1))

    def decision(self,r,x,y):
        k=self.index(x,y)
        v=self.price(r,k)
        a,b=self.roll(r,x,y)
        if r==0:return 'roll',v,(a,b),None
        l,h=self.price(0,k,r)
        if 2*h<=UNIT:reply='take'
        elif 2*l>=UNIT:reply='pass'
        else:raise ValueError('unproved reply')
        p,q=min(2*l,UNIT),min(2*h,UNIT)
        if a>=q:act='roll'
        elif b<=p:act='double'
        else:raise ValueError('unproved offer')
        return act,v,(a,b),(reply,(2*l,2*h),(p,q))


if __name__=='__main__':
    p=ArgumentParser(description=__doc__)
    p.add_argument('owner')
    p.add_argument('roller',nargs='?',type=parse)
    p.add_argument('opponent',nargs='?',type=parse)
    p.add_argument('--center')
    p.add_argument('--right',choices=['self','opponent','center'])
    p.add_argument('--opening',action='store_true')
    p.add_argument('--dice',nargs=2,type=int,choices=range(1,7))
    args=p.parse_args()
    with closing(Rights(args.owner,args.center)) as db:
        r={'self':1,'opponent':0,'center':db.center,None:db.center if args.center else 1}[args.right]
        if r is None:p.error('supply --center BASE for centered play')
        if args.opening:
            if r<2 or args.roller or args.opponent or db.late:p.error('requires a centered starting game')
            if args.dice and args.dice[0]==args.dice[1]:p.error('reroll ties')
            x=y=tuple(range(25-db.n,25))
            print('fresh game 0, given opening win',label(db.roll(r,x,y,True)))
        else:
            x,y=args.roller,args.opponent
            if not x or not y:p.error('supply two sets of checker distances')
            action,value,roll,offer=db.decision(r,x,y)
            print(action,label(value),'if rolling',label(roll))
            if offer:print('if doubled',offer[0],'roller after take',label(offer[1]),'pass 1')
        if args.dice:
            k,tr,v=db.choice(r,x,y,tuple(args.dice))
            print('checker',trace_text(tr),'child',k,'roller',label(v))
