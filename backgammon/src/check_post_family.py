"""Verify every one-away score in the original one-checker game.

No solver code or solver policy is used. Every prefix score is checked
with exact integer arithmetic. The infinite tail is checked on an entire
box of continuation rewards. See docs/series.md for the induction.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
from functools import lru_cache
from hashlib import sha256
import json
import lzma
from math import gcd
from pathlib import Path
import re

from check_mini import dest,positions,dice,check
from check_post_rate import Independent,terms,zero,total,product


def plan(folder):
    cfg=json.loads((folder/'plan').read_text())
    check(cfg['format']=='post-family1-v1' and len(cfg['prefix'])>=6,'incomplete plan')
    a,b,q=cfg['window']
    check(all(type(i) is int for i in (a,b,q)) and 0<q<=a<b<=2*q,'ratio window')
    return cfg


@lru_cache(maxsize=2)
def coefficients(path):
    check(re.fullmatch('[0-9a-f]{20}\\.xz',path.name),'bad name')
    blob=lzma.decompress(path.read_bytes())
    check(sha256(blob).hexdigest()[:20]+'.xz'==path.name,'wrong content')
    scale,raw=json.loads(blob)
    d=int(scale,16)
    check(d>0,'denominator')
    keys=((c,p,s) for c in range(3) for p in range(2) for s in positions)
    values={}
    for key,row in zip(keys,raw,strict=True):
        v=tuple(int(x,16) for x in row)
        check(len(v)==5 and min(v)>=0 and sum(v)<=d,'coefficient range')
        values[key]=v
    return d,values


def dot(v,stack):
    return sum(t*stack[j-1] for t,j in zip(v,terms,strict=True))


def steps(stack,D,num,den):
    stack=[num]+[v*den for v in stack[:5]]
    D*=den
    g=gcd(D,*stack)
    return [t//g for t in stack],D//g


class Grid:
    """All equities are from the trailer's perspective. A leader win pays 0."""
    def __init__(self,path,stack=None,window=None,allow=True):
        self.d,vectors=coefficients(path)
        self.vector=stack is None
        self.allow=allow
        self.count=Counter()
        self.cone=set()
        if self.vector:
            a,b,q=window
            self.lo=tuple(a**(j-1)*q**(6-j) for j in terms)
            self.hi=tuple(b**(j-1)*q**(6-j) for j in terms)
            self.db=vectors
            self.loss=zero
            self.unit={j:tuple(self.d if i==j else 0 for i in terms) for j in terms}
        else:
            self.db={k:dot(v,stack) for k,v in vectors.items()}
            self.loss=0
            self.unit={j:self.d*stack[j-1] for j in terms}

    def order(self,x,y):
        if not self.vector:return (x>y)-(x<y)
        cmp=Independent.order(self,x,y)
        if cmp:
            self.cone.add(tuple((a-b)*cmp for a,b in zip(x,y)))
        return cmp

    def times(self,k,x):
        return product(k,x) if self.vector else k*x

    def add(self,xs):
        return total(xs) if self.vector else sum(xs)

    def move(self,c,p,s,roll):
        choice=None
        for a,b in sorted(dest(*s,*roll)):
            if b:value=self.db[c,1-p,(a,b)]
            elif p:value=self.loss
            else:value=self.unit[(1+(c==2))*(2+(a>=19))]
            if choice is None or self.order(value,choice[0])==1-2*p:
                choice=value,(a,b)
        return choice

    def decision(self,c,p,s):
        price=self.add(self.move(c,p,s,r)[0] for r in dice)
        action='roll'
        if self.allow and c==1 and not p:
            yes=self.times(36,self.db[2,p,s])
            no=self.times(36,self.unit[1])
            take=self.order(yes,no)<=0
            offer=yes if take else no
            if self.order(offer,price)>0:
                action='double'
                price=offer
            action+=('/take' if take else '/pass')
        check(price==self.times(36,self.db[c,p,s]),(c,p,s,'Bellman'))
        return action

    def opening(self,c):
        return self.add(self.move(c,int(d<e),(24,24),(d,e))[0] for d,e in dice if d!=e)

    def verify(self):
        for c,p,s in self.db:
            self.count[self.decision(c,p,s)]+=1
            if not self.allow:
                check(self.db[c,p,s]==self.db[0,p,s],'one-away cube mismatch')
        return self.opening(1),self.opening(0)


def verify(folder,polynomial=None,compare=None,index=None):
    cfg=plan(folder)
    window=cfg['window']
    a,b,q=window
    # The tail needs no guesses about the smaller scores.
    tail=Grid(folder/cfg['tail'],window=window)
    x,y=tail.verify()
    den=30*tail.d
    check(0<sum(x)<=den and 0<sum(y)<=den,'invalid opening')
    print('tail verified',dict(tail.count),'window',window,flush=True)
    if polynomial:
        poly=list(map(int,Path(polynomial).read_text().splitlines()))
        check(len(poly)==7 and poly[0]<0 and poly[5]==0 and
              all(x[i]*(-poly[0])==den*poly[j] for i,j in enumerate(terms)),'rate mismatch')
        print('tail agrees with the rate polynomial',flush=True)
    if compare:
        from check_mini import Replay
        reference=Replay(compare,0,5,False)
    stack=[1]*6
    D=1
    inside=0
    seeds=[]
    openings=[]
    for n,name in enumerate(cfg['prefix'],1):
        row=Grid(folder/name,stack=stack,allow=n>1)
        post,craw=row.verify()
        div=30*row.d
        check(0<post<=stack[0]*div and 0<craw<=D*div,(n,'range'))
        if n==1:check(2*post==D*div,'fairness')
        if compare and n<=5:
            for used,value in [(0,craw),(1,post)]:
                check(2*Q(value,D*div)-1==reference.fresh(n,1,used),('mini',n,used))
        if a*post<=q*stack[0]*div<=b*post:inside+=1
        else:inside=0
        seeds.append(stack)
        stack,D=steps(stack,D,post,div)
        value=Q(stack[0],D)
        openings.append([hex(value.numerator),hex(value.denominator)])
        print('score',n,'in range',inside,'bits',D.bit_length(),flush=True)
    check(inside>=6,'missing six-score induction seed')
    # Second proof. Check the actual reward vector against every signed
    # linear choice made in the vector replay. Six consecutive successes
    # imply all later scores by the nonnegative opening recurrence.
    first=n+1
    for i in range(n,1,-1):
        if any(dot(v,seeds[i-1])<0 for v in tail.cone):break
        check(Q(dot(x,seeds[i-1]),den*seeds[i-1][0])==
              Q(int(openings[i-1][0],16),int(openings[i-1][1],16))/
              Q(int(openings[i-2][0],16),int(openings[i-2][1],16)),'opening ratio')
        first=i
    check(first+5<=n,'missing six-score policy seed')
    print('linear constraints',len(tail.cone),'stationary policy from',first)
    if index:
        data={'first':first,'prefix':openings}
        Path(index).write_bytes(lzma.compress(json.dumps(data,separators=(',',':')).encode(),preset=3))
    print('verified',n,'finite scores and one infinite tail',
          (n+1)*len(tail.db),'pre-roll nodes',(n+1)*len(tail.db)*36,'ordered rolls')
    return stack,D,(x,y,den)


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder',type=Path)
    parser.add_argument('--poly')
    parser.add_argument('--compare')
    parser.add_argument('--index',type=Path)
    args=parser.parse_args()
    verify(args.folder,args.poly,args.compare,args.index)
