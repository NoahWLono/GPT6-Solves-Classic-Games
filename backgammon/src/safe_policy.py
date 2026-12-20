"""Money policies certified by the precision, cutoff and weight tests.

Every call starts in exact play unless a remaining fallback horizon is
specified. The caller supplies both players' observed choices to advance.
The fallback horizon is shared by all decisions in a single checker turn.
"""
import argparse
from contextlib import closing
from fractions import Fraction as Q
from functools import lru_cache
import lzma
import mmap
from pathlib import Path
import struct
import subprocess
import tempfile

from cutoff_query import decision as cutoff_decision
from live_query import Live, UNIT, RIGHTS
from policy import S, D, trace_text
from query import active, parse, encode
from rules import side, plays, multiplier, consistent
from verify import ROLLS

LIMITS={'live':(None,33,119,172),'late':(None,36,120,167)}
GAP=256
P=S*D
SWAP=(1,0,2,3)


class Money:
    def __init__(self,n,variant='live',build='build',*,bar=False):
        if n not in (1,2,3) or variant not in LIMITS:
            raise ValueError("unsupported")
        self.n=n
        self.variant=variant
        self.dir=Path(build)
        self.name=variant+str(n)
        self.horizon=LIMITS[variant][n]
        stem=self.dir/f'decoded-{self.name}'
        self.coarse=Live(n,stem.with_suffix('.guard') if bar else self.dir/f'{self.name}.audit')
        self.m=self.coarse.m
        fine=stem.with_suffix('.raw') if bar else self.dir/f'fine-{self.name}.audit'
        with fine.open('rb') as f:
            self.data=mmap.mmap(f.fileno(),0,access=mmap.ACCESS_READ)
        if len(self.data)!=64*self.m*self.m:
            raise ValueError('wrong matrix size')
        points=stem.with_suffix('.txt').open() if bar else lzma.open(f'certs/points-{self.name}.xz','rt')
        with points as f:
            self.correction=dict(tuple(map(int,s.split())) for s in f)
        self.fallback=None
        self.at=None

    def close(self):
        self.data.close()
        self.coarse.db.close()
        if self.fallback:self.fallback.db.close()
        self.endpoints.cache_clear()
        self.rolled.cache_clear()

    def check(self,x,y):
        board=(side(*x,n=self.n),side(*y,n=self.n))
        if not x or not y or not consistent(board,self.n):
            raise ValueError("need two disjoint live sides")
        return board

    def raw(self,i,r):
        if not 0<=r<4:raise ValueError('invalid right')
        l,u=struct.unpack_from('<qq',self.data,64*i+16*r)
        if i>=3:
            a,b=divmod(i,self.m)
            # A live side with fewer than n active has a zero slot. Its
            # colex rank need not be smaller than every full side's rank.
            if self.variant=='late' or r==3 or self.has_off(a):l=max(l,-S)
            if self.variant=='late' or r==3 or self.has_off(b):u=min(u,S)
        return l,u

    @lru_cache(4)
    def full_sides(self):
        from itertools import combinations_with_replacement
        return {encode(t,self.n) for t in combinations_with_replacement(range(1,26),self.n)}

    def has_off(self,a):
        return a not in self.full_sides()

    def box(self,i,r):
        l,u=self.raw(i,r)
        key=4*i+r
        if key in self.correction:
            z=l*D+self.correction[key]
            return z,z
        return l*D,u*D

    def value(self,x,y,r):
        self.check(x,y)
        return tuple(Q(v,P) for v in self.box(self.coarse.ident(x,y),r))

    @lru_cache(256)
    def endpoints(self,x,y,dice):
        out={}
        for tr,(s,t) in plays(self.check(x,y),dice):
            idx=multiplier(t)-1 if s[0]==self.n else self.coarse.ident(active(t),active(s))
            out.setdefault(idx,tr)
        return out

    @lru_cache(256)
    def rolled(self,x,y,r,fine):
        l=u=0
        read=self.box if fine else self.coarse.value
        for d,e in ROLLS:
            boxes=[read(i,SWAP[r]) for i in self.endpoints(x,y,(d,e))]
            l-=(1+(d!=e))*min(b for _,b in boxes)
            u-=(1+(d!=e))*min(a for a,_ in boxes)
        return l,u

    def temporary_policy(self,remaining):
        # Materialize just the previous horizon, independently of stale
        # scratch files left by older queries. Reuse it for this whole turn.
        if remaining==self.at and self.fallback is not None:return self.fallback
        if not 1<=remaining<=self.horizon:raise ValueError("bad horizon")
        if self.fallback:self.fallback.db.close()
        with tempfile.TemporaryDirectory(dir=self.dir) as work:
            prev=Path(work)/'previous'
            extra=['single'] if self.variant=='late' else []
            subprocess.run([self.dir/'cutoff',str(self.n),'-',str(remaining),
                            *extra,'out='+str(prev)],check=True,stdout=subprocess.DEVNULL)
            self.fallback=Live(self.n,prev)
        self.at=remaining
        return self.fallback

    def decide(self,x,y,r,remaining=None):
        """Offer action and responder action before any voluntary roll."""
        self.check(x,y)
        if r==0:return 'roll',None
        if remaining==0:return 'roll','pass'
        if remaining is not None:
            return cutoff_decision(self.temporary_policy(remaining),x,y,r)[1:]
        l,u=self.rolled(x,y,r,True)
        a,b=self.rolled(x,y,0,True)
        if l>=min(36*P,2*b):act='roll'
        elif u<=min(36*P,2*a):act='double'
        else:raise ValueError('unresolved offer')
        if 2*b<=36*P:reply='take'
        elif 2*a>=36*P:reply='pass'
        else:raise ValueError('unresolved response')
        return act,reply

    def play(self,x,y,r,dice,remaining=None):
        """Use r=0 after accepting a double. Return row ID and legal trace."""
        legal=self.endpoints(x,y,dice)
        if remaining==0:
            i=min(legal)
        else:
            data=self.raw if remaining is None else self.temporary_policy(remaining).value
            i=min(legal,key=lambda j:(data(j,SWAP[r])[1],j))
        return i,legal[i]

    def advance(self,x,y,r,dice,observed,accepted=False,remaining=None,rolled_start=False):
        """End of a complete checker turn. None means continue exact play.

        r denotes the pre-offer right. observed is the actual successor ID.
        At a game-ending pass or bear-off there is no call to make.
        rolled_start skips the cube test when entering at a forced roll.
        """
        if r==0 and accepted:raise ValueError("ineligible offer")
        if observed<3:raise ValueError("game ended")
        legal=self.endpoints(x,y,dice)
        if observed not in legal:raise ValueError("impossible successor")
        if remaining is not None:
            if not 0<=remaining<=self.horizon:raise ValueError("bad horizon")
            return max(0,remaining-1)
        if r>=2:return None  # start monitoring on first owned pre-roll
        if r==1 and not rolled_start:
            a,b=self.rolled(x,y,0,False)
            c,d=self.rolled(x,y,1,False)
            if accepted:
                if min(36*UNIT,2*b)+36*GAP<c or 2*a>36*(UNIT+GAP):return self.horizon
            elif d+36*GAP<min(36*UNIT,2*a):return self.horizon
        k=SWAP[0 if accepted else r]
        best=min(self.coarse.value(j,k)[1] for j in legal)
        if self.coarse.value(observed,k)[0]>best+GAP:return self.horizon
        return None


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('variant',choices=list(LIMITS))
    p.add_argument('n',type=int,choices=(1,2,3))
    p.add_argument('x')
    p.add_argument('y')
    p.add_argument('--cube',choices=RIGHTS,default='center')
    p.add_argument('--dice',nargs=2,type=int)
    p.add_argument('--accepted',action='store_true',help='double offered and accepted this turn')
    p.add_argument('--bar',action='store_true',help='use the checkpoint restored by make test-pass')
    p.add_argument('--observed',type=int,help='actual successor ID after the dice')
    p.add_argument('--remaining',type=int,help='fallback turns left, omit for exact mode')
    a=p.parse_args()
    x,y=parse(a.x),parse(a.y)
    r=RIGHTS.index(a.cube)
    if a.accepted and r==0:p.error("roller could not offer")
    if a.observed is not None and not a.dice:p.error("observation requires dice")
    with closing(Money(a.n,a.variant,bar=a.bar)) as db:
        if a.remaining is None:print('equilibrium per stake',*db.value(x,y,r))
        elif not 0<=a.remaining<=db.horizon:p.error('bad remaining horizon')
        print('cube',*db.decide(x,y,r,a.remaining))
        if a.dice:
            d=tuple(a.dice)
            i,tr=db.play(x,y,0 if a.accepted else r,d,a.remaining)
            print('checker play',trace_text(tr),'successor',i)
            obs=a.observed if a.observed is not None else i
            if obs<3:print('terminal')
            else:
                h=db.advance(x,y,r,d,obs,a.accepted,a.remaining)
                print('next mode','exact' if h is None else f'fallback --remaining {h}')
