"""Exact cyclic solver for the three-stage comparison game. No checker boards."""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
import lzma
from pathlib import Path
from typing import Optional


def odds(r):
    if r<1 or r>Q(11,10) or 176*r>40*r*r+145:
        raise ValueError('tilt outside the comparison interval')
    a=(13-10*r)/3
    b=(7-4*r)/6
    return (r-b)/(1+r),(a+2*b)/(6+2*b)


@dataclass(frozen=True)
class Plan:
    # Start with D for player i, followed by S for 1-i, then T for i.
    i:int
    safe:Q
    intercept:Q
    next:Q
    offer:tuple[Optional[Q],Optional[Q],Optional[Q]]

    def at(self,back):
        select=(max,min)
        s,t,d=self.offer
        third=select[self.i](self.safe,self.intercept+self.next*back)
        if t is not None:third=select[self.i](third,t)
        first=third if s is None else select[1-self.i](third,s)
        last=first if d is None else select[self.i](first,d)
        return first,third,last


def close(a,b):
    # Unconstrained returning branch followed by the actual clipped gates.
    raw=(a.intercept+a.next*b.intercept)/(1-a.next*b.next)
    return a.at(b.at(raw)[2])[2]


def solve(n,m,spent,p,w,fresh):
    frozen=not spent and 1 in (n,m)
    after=spent or frozen
    def prize(i,j):
        if i==0:
            return Q(1) if n<=j else fresh[n-j,m,after]
        return Q(0) if m<=j else fresh[n,m-j,after]
    book={}
    s=1
    while s<max(n,m):s*=2
    while s:
        for owner in (0,1,2):  # 2 = center
            def offer(i,stage):
                if frozen or owner==1-i or s>=(n,m)[i]:return None
                passed=prize(i,s)
                taken=book[2*s,i,1-i][stage]
                return (min,max)[i](passed,taken)
            plans=[]
            for i in (0,1):
                simple=p*prize(i,s)+(1-p)*prize(1-i,s)
                plans.append(Plan(i,simple,w*prize(1-i,3*s),1-w,
                                  (offer(1-i,0),offer(i,1),offer(i,2))))
            dep=[close(plans[i],plans[1-i]) for i in (0,1)]
            for i in (0,1):
                a,b,c=plans[i].at(dep[1-i])
                if c!=dep[i]:raise ArithmeticError('closure')
                book[s,1-i,owner]=[a]
            for i in (0,1):
                _,b,c=plans[i].at(dep[1-i])
                book[s,i,owner].extend((b,c))
        s//=2
    fresh[n,m,spent]=(book[1,0,2][0]+book[1,1,2][0])/2
    return book


def emit(q):
    return f'{q.numerator:x}/{q.denominator:x}'


def produce(path,limit,r):
    if limit<1:raise ValueError('empty score grid')
    p,w=odds(r)
    fresh={}
    rows=0
    with lzma.open(path,'wt',encoding='ascii',preset=3) as f:
        print('TG1',limit,emit(r),file=f)
        for n in range(1,limit+1):
            for m in range(1,limit+1):
                for spent in (False,True):
                    b=solve(n,m,spent,p,w,fresh)
                    for s,i,c in sorted(b):
                        print(n,m,int(spent),s,i,c,*(emit(z) for z in b[s,i,c]),file=f)
                        rows+=1
    print(f'r={r} p={p} w={w} openings={len(fresh)} rows={rows} values={3*rows} bytes={path.stat().st_size}')
    return fresh


if __name__=='__main__':
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('file',type=Path)
    ap.add_argument('--limit',default=12,type=int)
    ap.add_argument('--tilt',default=Q(1097,1000),type=Q)
    a=ap.parse_args()
    table=produce(a.file,a.limit,a.tilt)
    for n,m in [(2,1),(4,3),(10,9),(12,11),(a.limit,a.limit)]:
        if n<=a.limit:
            print(f'{n} vs {m} pre={float(table[n,m,False]):.12f} spent={float(table[n,m,True]):.12f}')
