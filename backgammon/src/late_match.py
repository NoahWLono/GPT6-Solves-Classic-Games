"""Endgames with at most four active checkers per side of the standard fifteen."""
import argparse
from collections import Counter
from contextlib import closing
from fractions import Fraction as Q
from functools import lru_cache

from policy import Policy,trace_text
from factor_query import PackedPolicy,S
from query import parse
from verify import ROLLS


def affine(v,a,b):
    return tuple(a*t+b for t in v)


def flip(v):
    return -v[1],-v[0]


def positive(v):
    return tuple(max(Q(0),t) for t in v)


def mean(get):
    l=u=Q(0)
    for d,e in ROLLS:
        a,b=get((d,e))
        l+=(1+(d!=e))*a
        u+=(1+(d!=e))*b
    return l/36,u/36


def probability(v):
    return affine(v,Q(1,2),Q(1,2))


class MatchRules:
    def close(self):
        self.leader.cache_clear()
        self.forms.cache_clear()
        super().close()

    def dmp(self,x,y):
        a,b=self.value(self.index(x,y))
        return max(Q(-1),a),min(Q(1),b)

    def dmp_move(self,x,y,roll):
        idx,tr,(a,b)=self.choice(x,y,roll)
        return idx,tr,(max(Q(-1),a),min(Q(1),b))

    @lru_cache(1024)
    def leader(self,x,y):
        # Leader can only roll. Next, the trailer doubles if the
        # checker move did not already win the game for the leader.
        all_take=True
        def future(d):
            nonlocal all_take
            _,_,v=self.dmp_move(x,y,d)
            all_take&=v[0]>=0
            return positive(v)
        a,b=mean(future)
        l,u=self.dmp(x,y)
        return max(l,a),min(u if all_take else (1+u)/2,b)

    @lru_cache(1024)
    def forms(self,i):
        """Represent 36 times the signed leader value in two exact ways."""
        f,g=Counter(),Counter()
        if i>=3:
            a,b=divmod(i,self.m)
            g[i]+=36
            for d,e in ROLLS:
                j,_,(l,u)=self.dmp_move(decode(a,self.n),decode(b,self.n),(d,e))
                if l>=0:f[j]-=1+(d!=e)
                elif u<=0:g[j]+=1+(d!=e)
                else:raise ValueError("unproved sign")
        def reduce(c):
            const=Q(0)
            unknown=[]
            for j,w in c.items():
                l,u=self.value(j)
                if l==u:const+=l*w
                elif w:unknown.append((j,w))
            return const,tuple(sorted(unknown))
        return {reduce(f),reduce(g)}

    def declined_key(self,i,v):
        return v[1],i

    def trailer_rolled(self,x,y,roll):
        # Off-equilibrium checker choice after not offering as trailer.
        groups=self.endpoints(x,y,roll)
        vals={}
        for idx in groups:
            if idx<3:
                vals[idx]=(Q(0),Q(0))
            else:
                a,b=divmod(idx,self.m)
                vals[idx]=self.leader(decode(a,self.n),decode(b,self.n))
        best=min(groups,key=lambda i:self.declined_key(i,vals[i]))
        clear=all(j==best or vals[best][1]<=v[0] or self.forms(best)&self.forms(j)
                  for j,v in vals.items())
        # The true optimum is bounded even when two intervals intersect.
        return (best,groups[best],(-vals[best][1],-min(v[0] for v in vals.values())),clear)

    def state(self,x,y,phase,who):
        if who not in ('leader','trailer'):raise ValueError(who)
        v=self.dmp(x,y)
        if phase in ('decisive','taken'):return v,'roll',None
        if phase=='crawford':
            return affine(v,Q(1,2),Q(1 if who=='leader' else -1,2)),'roll',None
        if phase!='post':raise ValueError(phase)
        if who=='leader':return self.leader(x,y),'roll',None
        reply='take' if v[1]<=0 else 'pass' if v[0]>=0 else 'undetermined'
        return tuple(min(Q(0),z) for z in v),'double',reply


class Match(MatchRules,Policy):
    def __init__(self):
        super().__init__(3,'build/single3.audit','single','certs/lift-single3.xz')


class PackedMatch(MatchRules,PackedPolicy):
    def __init__(self,base,proof=None):
        super().__init__(base,proof)
        if self.mode!='single':
            self.close()
            raise ValueError('post-Crawford play requires the last-checker table')

    def close(self):
        self.raw_leader.cache_clear()
        super().close()

    @lru_cache(4096)
    def raw_leader(self,i):
        """Endpoints of 36*S*Z before sparse corrections, matching factor_post."""
        if i<3:return 0,0
        a,b=divmod(i,self.m)
        x,y=decode(a,self.n),decode(b,self.n)
        lower=upper=0
        all_take=True
        for d,e in ROLLS:
            ends=self.endpoints(x,y,(d,e))
            lo,hi=map(min,zip(*(self.base(j) for j in ends)))
            lower+=(1+(d!=e))*max(0,-hi)
            upper+=(1+(d!=e))*max(0,-lo)
            all_take&=hi<=0
        l,h=self.base(i)
        return max(36*l,lower),min(36*h if all_take else 18*(S+h),upper)

    def declined_key(self,i,v):
        return self.raw_leader(i)[1],i


@lru_cache(23751)
def decode(i,n=3):
    # Invert padded colex ranks without a search through board pairs.
    from math import comb
    x=[]
    for k in range(n,0,-1):
        p=max(z for z in range(26) if comb(z+k-1,k)<=i)
        i-=comb(p+k-1,k)
        if p:x.append(p)
    return tuple(reversed(x))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('phase',choices=['decisive','crawford','post','taken'])
    p.add_argument('roller',choices=['leader','trailer'])
    p.add_argument('x')
    p.add_argument('y')
    p.add_argument('--dice',type=int,nargs=2,choices=range(1,7))
    p.add_argument('--packed',help='base path of certified DSF2 late checker grids')
    p.add_argument('--proof',help='sparse DSF2 correction table, raw or XZ')
    p.add_argument('--declined',action='store_true',help='trailer rolled without offering in post-Crawford play')
    a=p.parse_args()
    if a.declined and (a.phase!='post' or a.roller!='trailer'):p.error('--declined requires post trailer')
    x,y=parse(a.x),parse(a.y)
    if a.proof and not a.packed:p.error('--proof requires --packed')
    with closing(PackedMatch(a.packed,a.proof) if a.packed else Match()) as db:
        v,act,reply=db.state(x,y,a.phase,a.roller)
        print('roller match win probability before cube',*probability(v))
        print('cube',act,'response',reply or 'none')
        if a.declined:
            q=mean(lambda d:db.trailer_rolled(x,y,d)[2])
            print('conditional on declining the offer opportunity',*probability(q))
        if a.dice:
            roll=tuple(a.dice)
            clear=True
            if a.declined:
                i,tr,z,clear=db.trailer_rolled(x,y,roll)
            else:
                i,tr,z=db.dmp_move(x,y,roll)
                if a.phase=='crawford':
                    z=affine(z,Q(1,2),Q(1 if a.roller=='leader' else -1,2))
                elif a.phase=='post':
                    if a.roller=='leader':z=positive(z)
                    else:print('checker play conditional on take')
            print('play' if clear else 'candidate',trace_text(tr),'successor',i,'match probability',*probability(z))
