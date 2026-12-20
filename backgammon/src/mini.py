"""One-checker full-board games. Exact rational renewal with a candidate policy.
Context (a,b,u,c,o) = away scores (both 0 for money), Crawford used, cube,
owner relative to roller (+1 roller, -1 opponent, 0 center).
"""
import argparse
from fractions import Fraction as F
from math import lcm
from pathlib import Path
import json
import lzma
import time
from renewal import states,actions
from verify import ROLLS,require

M=len(states)
idx={s:i for i,s in enumerate(states)}
cut=[idx[25,j] for j in range(1,26)]
guess_unit=10**30


def reverse(k):
    a,b,u,c,o=k
    return b,a,u,c,-o


def compress(v):
    denom=lcm(*(q.denominator for q in v))
    return [hex(denom)]+[hex(q.numerator*(denom//q.denominator)) for q in v]


def unpack(row):
    d=int(row[0],16)
    require(d>0 and len(row)==M+1,'denominator or size')
    return [F(int(q,16),d) for q in row[1:]]


def linear(A):
    """Fraction-free elimination on exact integer rows, then rational backsolve."""
    m=len(A)
    old=1
    for i in range(m):
        r=next(j for j in range(i,m) if A[j][i])
        A[i],A[r]=A[r],A[i]
        pivot=A[i][i]
        for j in range(i+1,m):
            a,b=A[j],A[i]
            coeff=a[i]
            for k in range(i+1,m+1):
                a[k],rem=divmod(pivot*a[k]-coeff*b[k],old)
                require(rem==0,'nonexact elimination')
        old=pivot
    v=[F(0)]*m
    for i in reversed(range(m)):
        v[i]=(F(A[i][-1])-sum(A[i][j]*v[j] for j in range(i+1,m)))/A[i][i]
    return v


class Engine:
    def __init__(self,cap=0,length=0,jacoby=False):
        require((bool(cap)!=bool(length)) and cap>=0 and length>=0 and
                not cap&(cap-1) and not (jacoby and length),'select cap or length')
        self.config=dict(cap=cap,length=length,jacoby=jacoby)
        self.values={}
        self.rolls={}
        self.fresh={}
        self.graph=actions()
        self.begun=time.monotonic()

    def opening(self,a,b,u):
        if (a,b,u) not in self.fresh:
            k=a,b,u,1,0
            self.layer(k)
            self.fresh[a,b,u]=(self.toss(k)-self.toss(reverse(k)))/2
            self.fresh[b,a,u]=-self.fresh[a,b,u]
        return self.fresh[a,b,u]

    def toss(self,k):
        # Conditional on this player winning the opening die comparison.
        a,b,u,c,o=k
        other=self.values[reverse(k)]
        def gain(t):
            return -other[idx[t]] if t[0] else self.award(k,-t[1])
        return sum(max(gain(t) for t in opts) for w,opts in self.graph[24,24] if w==2)/15

    def award(self,k,mult):
        a,b,u,c,o=k
        if not a:
            return F(c if self.config['jacoby'] and c==1 else c*mult)
        if a<=c*mult:
            return F(1)
        return self.opening(a-c*mult,b,int(u or min(a,b)==1))

    def offer(self,k):
        a,b,u,c,o=k
        if o<0 or (a and (c>=a or (min(a,b)==1 and not u))) or (
                not a and c>=self.config['cap']):
            return None
        take=a,b,u,2*c,-1
        self.layer(take)
        drop=self.award(k,1)
        return [min(drop,q) for q in self.rolls[take]]

    def layer(self,k):
        if k in self.values:
            return
        keys=sorted({k,reverse(k)})
        graph=[]
        offers=[]
        money=[]
        for key in keys:
            off=M*keys.index(reverse(key))
            opt=self.offer(key)
            offers.extend(opt if opt is not None else [None]*M)
            # Extra indices after live rows encode NEGATIVE terminal awards.
            base=len(keys)*M+len(money)
            money.extend([-self.award(key,f) for f in (2,3)])
            for s in states:
                graph.append([(w,tuple(off+idx[t] if t[0] else base-t[1]-2 for t in choices))
                              for w,choices in self.graph[s]])
        v=self.solve(keys,graph,offers,money)
        w=v+money
        r=[-sum(wgt*min(w[j] for j in opt) for wgt,opt in row)/36 for row in graph]
        require(all(x==(y if z is None else max(y,z)) for x,y,z in zip(v,r,offers)),
                'failed exact policy check')
        for i,key in enumerate(keys):
            self.values[key]=v[i*M:(i+1)*M]
            self.rolls[key]=r[i*M:(i+1)*M]
        print('stage',keys,'max bits',max(x.denominator.bit_length() for x in v),
              'elapsed',round(time.monotonic()-self.begun,2),flush=True)

    def solve(self,keys,graph,offers,money):
        # Rounding here is ONLY for proposing a policy. No value is accepted here.
        v=[0]*len(graph)+[round(q*guess_unit) for q in money]
        stop=[None if q is None else round(q*guess_unit) for q in offers]
        for _ in range(150):
            changed=0
            for i,row in enumerate(graph):
                x=0
                for w,choices in row:
                    j=choices[0] if len(choices)==1 else min(choices,key=v.__getitem__)
                    x-=w*v[j]
                x=(x+18)//36
                if stop[i] is not None:
                    x=max(stop[i],x)
                changed=max(changed,abs(v[i]-x))
                v[i]=x
            if changed<10:
                break
        for trial in range(10):
            policy=[]
            for i,row in enumerate(graph):
                p=[(w,min(opts,key=v.__getitem__)) for w,opts in row]
                if stop[i] is not None and 36*stop[i]>=-sum(w*v[j] for w,j in p):
                    p=None
                policy.append(p)
            exact=self.evaluate(keys,policy,offers,money)
            v=exact+money
            stop=offers
            valid=True
            for i,row in enumerate(graph):
                z=-sum(w*min(v[j] for j in opts) for w,opts in row)
                if stop[i] is not None:
                    z=max(z,36*stop[i])
                if z!=36*v[i]:
                    valid=False
                    break
            if valid:
                return exact
        raise ArithmeticError('unverified policy, no certificate produced')

    def evaluate(self,keys,policy,offers,money):
        cuts=[k*M+j for k in range(len(keys)) for j in cut]
        var={j:i for i,j in enumerate(cuts)}
        order=sorted(range(len(policy)),key=lambda i:i%M)
        d=lcm(*(q.denominator for q in money+[x for x in offers if x is not None]))
        # Unknowns are d times the value at each cut. A row's coefficient
        # denominator is 36^h where h is no-hit path height for this policy.
        rows=[None]*len(policy)
        for i in order:
            p=policy[i]
            if p is None:
                rows[i]=(1,{},int(d*offers[i]))
                continue
            unit=max((rows[j][0] for _,j in p if j<len(policy) and j not in var),default=1)
            vec={}
            rhs=0
            for w,j in p:
                if j in var:
                    col=var[j]
                    vec[col]=vec.get(col,0)-w*unit
                elif j>=len(policy):
                    rhs-=w*unit*int(money[j-len(policy)]*d)
                else:
                    scale,v,b=rows[j]
                    mul=w*(unit//scale)
                    rhs-=mul*b
                    for col,val in v.items():
                        vec[col]=vec.get(col,0)-mul*val
            rows[i]=36*unit,vec,rhs
        A=[]
        for num,i in enumerate(cuts):
            scale,vec,b=rows[i]
            A.append([(scale if col==num else 0)-vec.get(col,0)
                      for col in range(len(cuts))]+[b])
        x=linear(A)
        return [(F(b)+sum(q*x[j] for j,q in vec.items()))/(d*scale) for scale,vec,b in rows]

    def run(self):
        L=self.config['length']
        if L:
            for a in range(1,L+1):
                for b in range(1,a+1):
                    self.opening(a,b,0)
                    if b==1:
                        self.opening(a,b,1)
        else:
            self.opening(0,0,0)

    def write(self,path):
        obj=[self.config,[[list(k),compress(v)] for k,v in sorted(self.values.items())]]
        tmp=Path(str(path)+'.tmp')
        with lzma.open(tmp,'wt',preset=3) as f:
            json.dump(obj,f,separators=(',',':'))
        tmp.replace(path)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--length',type=int,default=0)
    ap.add_argument('--cap',type=int,default=0)
    ap.add_argument('--jacoby',action='store_true')
    ap.add_argument('path')
    a=ap.parse_args()
    engine=Engine(a.cap,a.length,a.jacoby)
    engine.run()
    engine.write(Path(a.path))
