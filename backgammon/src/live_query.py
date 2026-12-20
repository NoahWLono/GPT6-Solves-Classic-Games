"""Extract the normalized policies checked by check_live, one position at a time."""
from fractions import Fraction as F
from math import comb
from query import active, encode, parse
from rules import side, plays, consistent, multiplier
from verify import ROLLS
import argparse
import mmap
import struct

UNIT=2**28
RIGHTS=['theirs','ours','center','jacoby']


class Live:
    def __init__(self,n,path):
        self.n=n
        self.m=comb(25+n,n)
        with open(path,'rb') as f:
            self.db=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
        if len(self.db)!=self.m*self.m*32:
            raise ValueError('input size')

    def value(self,i,r):
        return struct.unpack_from('<ii',self.db,32*i+8*r)

    def ident(self,x,y):
        return encode(x,self.n)*self.m+encode(y,self.n)

    def choices(self,x,y,r,roll):
        a,b=side(*x,n=self.n),side(*y,n=self.n)
        if not x or not y or not consistent((a,b),self.n):
            raise ValueError('invalid live position')
        opts={}
        for trace,(s,t) in plays((a,b),roll):
            j=multiplier(t)-1 if s[0]==self.n else self.ident(active(t),active(s))
            if j in opts:
                continue
            l,u=self.value(j,[1,0,2,3][r])
            opts[j]=(-u,-l,trace)
        chosen=min(opts,key=lambda j:(-opts[j][0],j))
        return opts[chosen],max(q[1] for q in opts.values())

    def policy(self,x,y,r):
        # The certified tie breaks use the exact integer inequalities.
        roll=sum((1+(d!=e))*self.choices(x,y,r,(d,e))[0][0] for d,e in ROLLS)
        if r==0:
            return 'roll',None
        l,h=self.value(self.ident(x,y),0)
        offer=36*min(UNIT,2*l)>roll
        return ('double' if offer else 'roll'), ('take' if 2*h<=UNIT else 'pass')

    def opening(self,r):
        start=tuple(range(25-self.n,25))
        opts=[self.choices(start,start,r,(d,e)) for d,e in ROLLS if d!=e]
        return F(sum(q[0] for q,_ in opts),15*UNIT),F(sum(h for _,h in opts),15*UNIT)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('n',type=int,choices=[1,2,3])
    ap.add_argument('file')
    ap.add_argument('x',nargs='?')
    ap.add_argument('y',nargs='?')
    ap.add_argument('--cube',choices=RIGHTS,default='jacoby')
    ap.add_argument('--dice',type=int,nargs=2)
    a=ap.parse_args()
    db=Live(a.n,a.file)
    r=RIGHTS.index(a.cube)
    if a.x is None and a.y is None and r>=2:
        print('conditional on winning the opening toss',*db.opening(r))
    elif a.x and a.y:
        x,y=parse(a.x),parse(a.y)
        action,answer=db.policy(x,y,r)
        bounds=db.value(db.ident(x,y),r)
        print('equity per unit',*[F(n,UNIT) for n in bounds])
        print('policy',action,'response to a legal offer',answer)
        if a.dice:
            (lo,hi,tr),upper=db.choices(x,y,r,tuple(a.dice))
            print('conditional on rolling at current cube',tr or 'dance',F(lo,UNIT),F(upper,UNIT))
    else:
        ap.error('supply both sides, or neither for centered opening')
