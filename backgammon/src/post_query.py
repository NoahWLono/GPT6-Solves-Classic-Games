"""One original checker on each side, any one-away score.

Evaluate the certified recurrence by binary powering. Directed decimal
arithmetic uses integer coefficients and unrestricted integer exponents.
This reader trusts the published files. Run make check-post for replay.
"""
import argparse
import json
import lzma
from math import lcm
from pathlib import Path

from check_post_family import Q, Grid, terms, plan, check, positions, dice


def matvec(A,v,inner):
    return [inner(row,v) for row in A]


def apply_power(A,k,v,inner):
    while k:
        if k&1:v=matvec(A,v,inner)
        k//=2
        if k:
            columns=list(zip(*A))
            A=[[inner(row,col) for col in columns] for row in A]
    return v


def weights(z,d):
    return [Q(z[terms.index(i)],d) if i in terms else Q(0) for i in range(1,7)]


def companion(first):
    return [first]+[[Q(int(i==j)) for j in range(6)] for i in range(5)]


class DecimalBound:
    """A nonnegative quantity is represented by (m,e), meaning m * 10**e."""
    def __init__(self,prec,upper):
        self.prec=prec
        self.upper=upper

    def div(self,m,d):
        return (m+(d-1 if self.upper else 0))//d

    def normalize(self,m,e):
        if not m:return 0,0
        shift=len(str(m))-self.prec
        if shift<=0:return m,e
        q=self.div(m,10**shift)
        if q==10**self.prec:return q//10,e+shift+1
        return q,e+shift

    def convert(self,value):
        # Positive-side shift. 0.30103 is an upper bound on log10(2).
        a,b=value.numerator,value.denominator
        check(0<=a<=b,'invalid probability')
        if a==0:return (0,0)
        shift=self.prec+1+(b.bit_length()-a.bit_length())*30103//100000
        return self.normalize(self.div(a*10**shift,b),-shift)

    def inner(self,x,y):
        entries=[(a*b,c+d) for (a,c),(b,d) in zip(x,y,strict=True) if a and b]
        if not entries:return (0,0)
        # No unbounded shift even if exponents are very far apart.
        e=max(b for a,b in entries)-2*self.prec-2
        s=0
        for m,f in entries:
            if f>=e:s+=m*10**(f-e)
            elif e-f>2*self.prec:s+=int(self.upper)
            else:s+=self.div(m,10**(e-f))
        return self.normalize(s,e)

    def value(self,h,k,v,w,digits):
        A=[[self.convert(x) for x in row] for row in companion(h)]
        q=apply_power(A,k,list(map(self.convert,v)),self.inner)
        num,e=self.inner(q,list(map(self.convert,w)))
        return DecimalBound(digits,self.upper).normalize(num,e)


def decimal(x):
    a,e=x
    if not a:return '0'
    s=str(a)
    return s[0]+('.'+s[1:] if len(s)>1 else '')+'e'+str(e+len(s)-1)


class Query:
    def __init__(self,root,n,c=1,p=0):
        check(n>=1 and c in (0,1,2) and p in (0,1),'context')
        check(n>1 or c!=2,'no take at double match point')
        self.c,self.p,self.n=c,p,n
        folder=root/'postfamily'
        cfg=plan(folder)
        data=json.loads(lzma.decompress((root/'post1.index.xz').read_bytes()))
        first=data['first']
        P=[Q(1)]+[Q(int(a,16),int(b,16)) for a,b in data['prefix']]
        check(2<=first<=len(P)-6,'index')
        self.k=max(0,n-first)
        t=min(n,first)
        self.stack=[P[max(0,t-j)] for j in range(1,7)]
        if n>=first:
            self.grid=Grid(folder/cfg['tail'],window=cfg['window'])
            self.h=weights(self.grid.opening(1),30*self.grid.d)
            self.den=self.grid.d
        else:
            d=lcm(*(a.denominator for a in self.stack))
            self.grid=Grid(folder/cfg['prefix'][n-1],stack=[int(a*d) for a in self.stack],allow=n>1)
            self.den=d*self.grid.d
            self.h=[Q(0)]*6

    def expression(self,z,scale=1):
        if self.grid.vector:
            return weights(z,scale*self.den)
        # Scalar values already include the continuation vector.
        return [Q(z,scale*self.den)]

    def exact(self,w):
        if len(w)==1:return w[0]
        def inner(x,y):return sum(a*b for a,b in zip(x,y,strict=True))
        return inner(w,apply_power(companion(self.h),self.k,self.stack,inner))

    def bounds(self,w,digits):
        guard=digits+len(str(self.n))+10
        out=[]
        for up in (False,True):
            calc=DecimalBound(guard,up)
            if len(w)==1:out.append(DecimalBound(digits,up).normalize(*calc.convert(w[0])))
            else:out.append(calc.value(self.h,self.k,self.stack,w,digits))
        return out

    def lookup(self,s=None,roll=None):
        g,c,p=self.grid,self.c,self.p
        if s is None:
            check(c!=2,'a taken cube is unavailable at opening')
            yield 'opening',self.expression(g.opening(c),30)
            if roll is None:return
            check(roll[0]!=roll[1],'equal opening dice are rerolled')
            p=int(roll[0]<roll[1])
            s=(24,24)
        else:
            action=g.decision(c,p,s)
            yield 'pre-roll '+action,self.expression(g.db[c,p,s])
            if g.allow and c==1 and not p:
                yield 'after take',self.expression(g.db[2,p,s])
                yield 'after pass',self.expression(g.unit[1])
                yield 'roll',self.expression(g.add(g.move(c,p,s,r)[0] for r in dice),36)
        if roll:
            z,xy=g.move(c,p,s,roll)
            yield ('leader' if p else 'trailer')+' chooses (opponent,mover) '+str(xy),self.expression(z)


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('away',type=int)
    ap.add_argument('--root',type=Path,default=Path('certs'))
    ap.add_argument('--tier',choices=['crawford','post','paid'],default='post')
    ap.add_argument('--leader-rolls',action='store_true')
    ap.add_argument('--board',type=int,nargs=2,metavar=('MOVER','OPPONENT'))
    ap.add_argument('--dice',type=int,nargs=2,metavar=('D','E'))
    ap.add_argument('--digits',type=int,default=24)
    ap.add_argument('--exact',action='store_true',help='print fractions in hexadecimal, for modest scores')
    a=ap.parse_args()
    check(2<=a.digits<=500,'precision out of range')
    check(not a.board or tuple(a.board) in positions,'invalid board')
    check(a.board or not a.leader_rolls,'opening order is set by the dice')
    check(not a.dice or tuple(a.dice) in dice,'invalid dice')
    q=Query(a.root,a.away,['crawford','post','paid'].index(a.tier),int(a.leader_rolls))
    print('trailer match-winning probability',a.away,'away,',a.tier)
    for label,w in q.lookup(a.board and tuple(a.board),a.dice and tuple(a.dice)):
        lo,hi=q.bounds(w,a.digits)
        print(label,'['+decimal(lo)+', '+decimal(hi)+']')
        if a.exact:
            v=q.exact(w)
            print('rational',hex(v.numerator)+'/'+hex(v.denominator))


if __name__=='__main__':main()
