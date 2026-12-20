"""Standalone exact checker for one-man cube and match certificates.
Does not import the solver, its move generator or its indexing code.
"""
import argparse
from fractions import Fraction
import json
import lzma
from functools import lru_cache
from itertools import product

positions=[(x,s-x) for s in range(2,51) for x in range(1,26) if 1<=s-x<=25 and s!=25]
dice=list(product(range(1,7),repeat=2))


def check(ok,detail):
    if not ok:
        raise ValueError(detail)


@lru_cache(None)
def dest(x,y,d,e):
    """The only moving checker cannot be blocked. Edit distances directly."""
    seqs=[(d,)*4] if d==e else [(d,e),(e,d)]
    results=[]
    for seq in seqs:
        p,q=x,y
        for i,die in enumerate(seq,1):
            p=max(0,p-die)
            if not p:
                break
            if p+q==25:
                q=25
        results.append(((i,die if i==1 else 0),q,p))
    rank=max(a for a,q,p in results)
    return set((q,p) for a,q,p in results if a==rank)


def flip(key):
    a,b,u,c,w=key
    return b,a,u,c,-w


class Replay:
    def __init__(self,path,cap,length,jacoby):
        self.jacoby=jacoby
        self.cap=cap
        self.length=length
        with lzma.open(path,'rt') as f:
            config,rows=json.load(f)
        check(config==dict(cap=cap,length=length,jacoby=jacoby),'mode')
        check((length>0 and cap==0 and not jacoby) or
              (length==0 and cap>0 and not cap&(cap-1)),'unsupported game')
        self.table={}
        for k,packed in rows:
            k=tuple(k)
            den=int(packed[0],16)
            check(len(packed)==602 and den>0 and k not in self.table,k)
            self.table[k]=dict(zip(positions,(Fraction(int(x,16),den) for x in packed[1:]),strict=True))
        # All unit-cube score contexts, closed under swaps and legal takes.
        required={(a,b,used,1,0) for a in range(1,length+1) for b in range(1,length+1)
                  for used in ([0,1] if min(a,b)==1 else [0])}
        if cap:
            required={(0,0,0,1,0)}
        frontier=list(required)
        while frontier:
            k=frontier.pop()
            for key in (flip(k),self.double(k)):
                if key and key not in required:
                    required.add(key)
                    frontier.append(key)
        check(set(self.table)==required,('domain',required^set(self.table)))

    def double(self,key):
        a,b,u,c,o=key
        if o==-1:
            return None
        if self.length:
            if (not u and (a==1 or b==1)) or c>=a:
                return None
        elif 2*c>self.cap:
            return None
        return a,b,u,2*c,-1

    @lru_cache(None)
    def win(self,key,factor):
        a,b,u,c,_=key
        if not self.length:
            return Fraction(1 if self.jacoby and c==1 else c*factor)
        if c*factor>=a:
            return Fraction(1)
        return self.fresh(a-c*factor,b,int(bool(u or a==1 or b==1)))

    def choices(self,key,pos,roll):
        other=self.table[flip(key)]
        return {(q,p):-other[q,p] if p else self.win(key,2+(q>=19))
                for q,p in dest(*pos,*roll)}

    @lru_cache(None)
    def fresh(self,a,b,u):
        k=a,b,u,1,0
        return sum(max(self.choices(k,(24,24),r).values()) if r[0]>r[1] else
                   -max(self.choices(flip(k),(24,24),r).values())
                   for r in dice if r[0]!=r[1])/30

    @lru_cache(None)
    def roll(self,key,pos):
        # Sum the 36 ordered dice outcomes exactly. Aggregate equal successors
        # before rational addition to limit the cost of large denominators.
        other=self.table[flip(key)]
        count={}
        for r in dice:
            q,p=max(dest(*pos,*r),key=lambda t: -other[t] if t[1] else self.win(key,2+(t[0]>=19)))
            count[q,p]=count.get((q,p),0)+1
        return sum(n*(-other[q,p] if p else self.win(key,2+(q>=19)))
                   for (q,p),n in count.items())/36

    def decision(self,key,pos):
        stay=self.roll(key,pos)
        take=self.double(key)
        if take is None:
            return stay,'roll'
        yes=self.roll(take,pos)
        no=self.win(key,1)
        offer=min(yes,no)
        return max(stay,offer),('roll' if stay>=offer else 'double')+(
            '/take' if yes<=no else '/pass')

    def verify(self):
        counts={}
        for key,row in self.table.items():
            for pos,q in row.items():
                v,act=self.decision(key,pos)
                check(v==q,(key,pos,'Bellman'))
                counts[act]=counts.get(act,0)+1
        print('contexts',len(self.table),'live',len(self.table)*601,'tie-broken policies',counts)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('file')
    ap.add_argument('--length',type=int,default=0)
    ap.add_argument('--cap',type=int,default=0)
    ap.add_argument('--jacoby',action='store_true')
    ap.add_argument('--context',type=int,nargs=5,metavar=('A','B','USED','STAKE','OWNER'))
    ap.add_argument('--position',type=int,nargs=2,default=[24,24])
    ap.add_argument('--dice',type=int,nargs=2)
    a=ap.parse_args()
    game=Replay(a.file,a.cap,a.length,a.jacoby)
    if not a.context:
        game.verify()
    else:
        key,pos=tuple(a.context),tuple(a.position)
        print('pre-roll',game.decision(key,pos))
        if a.dice:
            check(tuple(a.dice) in dice,'invalid roll')
            opts=game.choices(key,pos,tuple(a.dice))
            print('best next (opponent,roller)',max(opts,key=opts.get),'equity',max(opts.values()))
