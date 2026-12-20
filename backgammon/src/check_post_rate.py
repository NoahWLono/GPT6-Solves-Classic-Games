"""Independent check of a geometric post-Crawford boundary for one original checker."""
import argparse
from collections import Counter
from decimal import Decimal,localcontext
from fractions import Fraction as Q
from functools import lru_cache
import json
import lzma
from math import gcd
from pathlib import Path

from check_mini import dest,positions,dice,check

terms=(1,2,3,4,6)
zero=(0,)*5


def product(k,v):
    return tuple(k*i for i in v)


def total(rows):
    return tuple(sum(col) for col in zip(*rows))


class Independent:
    def __init__(self,path):
        with lzma.open(path,'rt') as f:data=json.load(f)
        check(data['format']=='post1-v1','format')
        d=int(data['denominator'],16)
        a,b,q=map(int,data['bracket'])
        check(d>0 and 0<q<=a<b<=2*q,'scales')
        self.d=d
        self.a,self.b,self.q=a,b,q
        self.lo=tuple(a**i*q**(6-i) for i in terms)
        self.hi=tuple(b**i*q**(6-i) for i in terms)
        self.unit={i:tuple(d if i==j else 0 for j in terms) for i in terms}
        self.db={}
        keys=[(c,p,s) for c in (1,2) for p in (0,1) for s in positions]
        for key,raw in zip(keys,data['values'],strict=True):
            v=tuple(int(t,16) for t in raw)
            check(len(v)==5 and min(v)>=0 and sum(v)<=d,'coefficient range')
            self.db[key]=v
        self.count=Counter()

    def order(self,x,y):
        # Difference evaluated with outward endpoints, including negative coefficients.
        if x==y:
            self.count['polynomial ties']+=1
            return 0
        lo=hi=0
        for u,v,l,h in zip(x,y,self.lo,self.hi):
            t=u-v
            lo+=t*(l if t>=0 else h)
            hi+=t*(h if t>=0 else l)
        self.count['strict comparisons']+=1
        if lo>0:return 1
        if hi<0:return -1
        raise ValueError('bracket not narrow enough to certify a comparison')

    def movement(self,c,p,s,roll):
        results=sorted(dest(*s,*roll))
        chosen=None
        for a,b in results:
            if b:price=self.db[c,1-p,(a,b)]
            else:price=zero if p else self.unit[c*(2+(a>=19))]
            if chosen is None or self.order(price,chosen[0])==(1-2*p):
                chosen=price,(a,b)
        return chosen

    @lru_cache(None)
    def rolling(self,c,p,s):
        return total(self.movement(c,p,s,r)[0] for r in dice)

    def inspect(self,c,p,s):
        best=self.rolling(c,p,s)
        action='roll'
        if c==1 and p==0:
            pay=product(36,self.unit[1])
            accept=product(36,self.db[2,p,s])
            take=self.order(accept,pay)<=0
            price=accept if take else pay
            if self.order(price,best)>0:
                action='double'
                best=price
            action+=('/take' if take else '/pass')
        check(best==product(36,self.db[c,p,s]),(c,p,s,'Bellman equality'))
        return action

    def verify(self):
        acts=Counter()
        for c,p,s in self.db:
            acts[self.inspect(c,p,s)]+=1
        print('states',len(self.db),'ordered checker decisions',36*len(self.db),'policies',dict(acts))
        x=total(self.movement(1,int(d<e),(24,24),(d,e))[0] for d,e in dice if d!=e)
        common=30*self.d
        check(min(x)>=0 and 0<sum(x)<=common,'opening coefficients')
        lower=sum(v*k for v,k in zip(x,self.lo))
        higher=sum(v*k for v,k in zip(x,self.hi))
        check(lower<=common*self.q**6<=higher,'root not enclosed')
        g=gcd(common,*x)
        # Coefficients of 1,t,...,t^6, ascending, of H(t)-1.
        polynomial=[-common//g]+[0]*6
        for t,n in zip(terms,x):polynomial[t]=n//g
        print('comparisons',dict(self.count))
        print('positive root between',Q(self.a,self.q),Q(self.b,self.q))
        print('decay factor between',Q(self.q,self.b),Q(self.q,self.a))
        with localcontext() as ctx:
            ctx.prec=36
            print('reciprocal midpoint about',Decimal(2*self.q)/Decimal(self.a+self.b))
        return polynomial


if __name__=='__main__':
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('file')
    ap.add_argument('--poly')
    ap.add_argument('--decision',nargs=4,type=int,metavar=('CUBE','LEADER_ROLLS','MOVER','OPPONENT'))
    ap.add_argument('--dice',nargs=2,type=int,choices=range(1,7))
    arg=ap.parse_args()
    cert=Independent(arg.file)
    data=cert.verify()
    if arg.poly:Path(arg.poly).write_text(''.join(str(t)+'\n' for t in data))
    if arg.decision:
        c,p,x,y=arg.decision
        print('decision',cert.inspect(c,p,(x,y)))
        if arg.dice:print('chosen successor if rolling',cert.movement(c,p,(x,y),arg.dice)[1])
