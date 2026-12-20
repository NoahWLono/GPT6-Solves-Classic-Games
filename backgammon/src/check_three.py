"""Exact policy audit for n-away against three- or four-away with one original checker.

Each proposed strategy has its own rational award chart. Check the charts
by direct substitution, the finite score inequalities by boxes and the
tail by a forced recurrence followed by a second nonnegative recurrence.
"""
from fractions import Fraction as Q
from pathlib import Path
from time import monotonic
import argparse
import lzma
from math import lcm
from check_mini import check,Replay
from award_rows import Chart,NUM,WIDTH,STATES
from score_basis import weights

BITS=192
U=1<<BITS
LABELS=(24,16,12,8,6,4,3,2,1,-1,-2,-3)
SCALES=(1,2,2,4,4,8)
OWNERS=(None,1,0,0,1,1)
NAMES=('center','two-L','two-T','four-T','four-L','eight-L')


def contexts(n,m=3):
    """Build the ownership tree independently of the producer."""
    check(n>=2,'before Crawford')
    check(m in (3,4),'score family')
    result={}
    def visit(c,owner):
        k=list(zip(SCALES,OWNERS)).index((c,owner))
        result[k]=tuple(visit(2*c,1-p) if owner in (None,p) and c<[n,m][p]
                        else None for p in (0,1))
        return k
    visit(1,None)
    return result


def read_plan(path,m=3):
    rows=path.read_text().splitlines()
    fmt,last=rows[0].split()
    last=int(last)
    check(fmt=={3:'three-v1',4:'four-v1'}[m] and rows[-1]=='end','incomplete trace')
    plan={}
    for line in rows[1:-1]:
        n,*delta=map(int,line.split())
        check(2<=n<=last and n>max(plan,default=0) and len(delta)==len(set(delta)),
              'noncanonical update')
        layers=contexts(n,m)
        check(all(0<=j<6*WIDTH and j//WIDTH in layers for j in delta),'unavailable layer')
        plan[n]=delta
    check(set((2,3,5))<=plan.keys(),'missing legality transition')
    return last,plan


def apply(bits,delta):
    for bit in delta:
        layer,z=divmod(bit,WIDTH)
        i,k=divmod(z,23)
        bits[layer][i]^=1<<k


def traces(plan,n):
    b=[[0]*NUM for _ in SCALES]
    for t,delta in plan.items():
        if t>n:break
        apply(b,delta)
    return b


def make(charts,bits,n,detail=False,needed=0,m=3):
    """Rebuild an affected chart and its parents. Unchanged charts are reused."""
    rel=contexts(n,m)
    count=0
    def get(k):
        nonlocal count
        if k is None:return
        kids=tuple(get(j) for j in rel[k])
        chart=charts[k]
        if chart is None or chart.actions!=bits[k] or chart.children!=kids:
            chart=charts[k]=Chart(SCALES[k],m,bits[k][:],kids,detail)
            count+=1
        return chart
    get(needed)
    return count


def interval(q):
    return (q.numerator*U//q.denominator, -((-q.numerator*U)//q.denominator))


def terms(labels,nums,den,rpow):
    return tuple((j,*interval(Q(x,den)*(rpow[j] if j>0 else 1)))
                 for j,x in zip(labels,nums,strict=True) if x)


def transform(base,tickets):
    left=right=0
    for j,a,b in base:
        x,y=tickets[j]
        left+=a*x
        right+=b*y
    return left>>BITS,(right+U-1)>>BITS


def mul(x,y):
    return (x[0]*y[0])>>BITS,(x[1]*y[1]+U-1)>>BITS


def ratio(x,y):
    check(y[0]>0,'positive anchor')
    return (x[0]*U//y[1],(x[1]*U+y[0]-1)//y[0])


class Prices:
    def __init__(self,root,limit,prior=None):
        r,P,C,h,d=weights(root)
        check(1<r<2 and min(h)>=0 and len(h)==6 and len(d)==6,'price basis')
        self.r,self.h,self.d=r,h,d
        powers=[r**i for i in range(25)]
        self.powers=powers
        self.paid=list(map(interval,powers))
        self.P=[interval(x*r**i) for i,x in enumerate(P)]
        self.C=[interval(x*r**i) for i,x in enumerate(C)]
        for a,b in zip(P,C):
            check(0<b<=a<=1,'boundary')
        H,D=(terms(range(1,7),z,1,powers) for z in (h,d))
        for i in range(len(P),limit+1):
            past={j:self.P[i-j] for j in range(1,7)}
            self.P.append(transform(H,past))
            self.C.append(transform(D,past))
        self.labels=LABELS[:-1] if prior is None else LABELS
        self.prior=prior
        self.m=3 if prior is None else 4
        self.lower={-1:self.P,-2:self.C}
        self.known={-1:P,-2:C}
        if prior is not None:
            check(prior.m==3 and len(prior.G)>limit and prior.r==r,'three-away prefix')
            self.lower={-1:prior.G,-2:self.P,-3:self.C}
            self.known={-1:prior.exactG,-2:P,-3:C}
        self.G=[interval(Q(1)),interval((1-C[self.m])*r)]
        self.exactG=[Q(1),1-C[self.m]]
        self.hulls=0
        self.direct=0
        self.ties=0

    def advance(self,chart,first,last):
        check(first==len(self.G),'gap')
        labels=chart.labels
        a,b=chart.opening()
        check(min(a)>=0 and sum(a)<=b,'opening weights')
        base=terms(labels,a,b,self.powers)
        for n in range(first,last+1):
            row={j:(self.G[n-j] if j<=n else interval(self.r**(n-j))) for j in labels if j>0}
            for j,z in self.lower.items():row[j]=z[n]
            lo,hi=transform(base,row)
            check(0<lo<=hi and hi-lo<1<<(BITS-120),('loss of precision',n))
            self.G.append((lo,hi))
            if n<=24:
                win=self.exactG
                v=sum(t*(win[max(n-j,0)] if j>0 else self.known[j][n])
                      for j,t in zip(labels,a,strict=True))/b
                self.exactG.append(v)
                check(lo<=v*self.r**n*U<=hi,('scale mismatch',n))

    def exact_gap(self,n,labels,z):
        check(n<len(self.exactG),('unseparated test beyond exact range',n))
        self.direct+=1
        v=sum(t*(self.exactG[max(n-j,0)] if j>0 else self.known[j][n])
              for j,t in zip(labels,z,strict=True) if t)
        if not v:self.ties+=1
        return v

    def window(self,n,tail=False):
        A=self.force if tail else self.G
        anchor=A[n-1]
        result=[]
        for j in self.labels:
            if j<=0:
                if tail:
                    x=self.C[n] if self.m==4 and j==-1 else (0,0)
                else:
                    x=self.lower[j][n]
            elif j>=n:
                x=self.paid[n]
            else:
                x=mul(self.paid[j],A[n-j])
            result.append(self.paid[1] if j==1 else ratio(x,anchor))
        return result

    def check_box(self,indices,rows,offset,labels,tests):
        # Bound each coordinate after dividing by the same positive
        # anchor. A failed box is subdivided only for unsettled signs.
        self.hulls+=1
        if len(rows)==1:
            low,high=zip(*(rows[0][j] for j in indices))
        else:
            low=tuple(min(s[j][0] for s in rows) for j in indices)
            high=tuple(max(s[j][1] for s in rows) for j in indices)
        left=[]
        for z in tests:
            x=sum(a*(l if a>0 else u) for a,l,u in zip(z,low,high))
            if x>=0: continue
            if len(rows)>1:
                left.append(z)
            else:
                check(self.exact_gap(offset,labels,z)>=0,
                      ('profitable deviation',offset,labels,float(Q(x,max(map(abs,z))*U))))
        if left:
            split=len(rows)//2
            self.check_box(indices,rows[:split],offset,labels,left)
            self.check_box(indices,rows[split:],offset+split,labels,left)

    def verify(self,charts,first,last,tail=False):
        for n in range(first,last+1,4096):
            rows=[self.window(i,tail) for i in range(n,min(n+4096,last+1))]
            for k in contexts(first,self.m):
                chart=charts[k]
                labels=chart.labels
                indices=[LABELS.index(j) for j in labels]
                self.check_box(indices,rows,n,labels,chart.tests)

    def match(self,ref,n,charts):
        check(self.exactG[n]==(ref.fresh(n,self.m,0)+1)/2,('small opening mismatch',n))
        for k in contexts(n,self.m):
            h=charts[k]
            v=[self.exactG[max(n-j,0)] if j>0 else self.known[j][n]
               for j in h.labels]
            d=lcm(*(x.denominator for x in v))
            w=[int(x*d) for x in v]
            for i,(p,s) in enumerate(STATES):
                own=OWNERS[k]
                ctx=((self.m,n) if p else (n,self.m))+(0,SCALES[k],0 if own is None else 1 if p==own else -1)
                x=ref.table[ctx][s]
                value=sum(a*b for a,b in zip(w,h.db[i]))
                check((2*value-d*h.den)*x.denominator==(1-2*p)*x.numerator*d*h.den,
                      ('small chart mismatch',n,k,p,s))

    def tail(self,charts,first,last):
        h=charts[0]
        nums,den=h.opening()
        w={j:Q(x,den) for j,x in zip(h.labels,nums)}
        check(all(w.get(j,0)==(self.h[j-1] if j<=6 else 0) for j in range(1,25)),
              'tail win weights')
        check(w[-1]==0 and w[-2]>0,'tail loss term')
        check(last>=first+29 and last>=69,'insufficient seeds')
        # Divide the forcing test by b2>0. The winning terms are
        # applied to C at three-away, P+(b3/b2)C at four-away.
        # At four-away a leader pass at one yields a further C.
        self.b2=w[-2]
        self.b3=w.get(-3,Q(0))
        self.force=self.C
        self.stationary=first
        if self.m==4:
            check(last-5>=self.prior.stationary and self.b2==self.prior.b2 and self.b3>0,
                  'lower-score convolution')
            beta=interval(self.b3/self.b2)
            self.force={}
            for i in range(last-29,last+1):
                lo,hi=mul(self.C[i],beta)
                self.force[i]=self.P[i][0]+lo,self.P[i][1]+hi
        self.verify(charts,last-5,last,True)
        print('double recurrence seed',last-5,last,'loss at two',float(self.b2))

    def save(self,path):
        # A normalized value lies between y and y+2 at the index scale.
        precision=144
        def encode(values):
            out=bytearray()
            for x,y in values:
                q=x>>(BITS-precision)
                check(q>=0 and y<=(q+2)<<(BITS-precision),'index width')
                out.extend(q.to_bytes(20,'little'))
            return out
        fmt='third-v2' if self.m==3 else 'fourth-v2'
        header=(self.r,self.b2,*self.h,*self.d)
        if self.m==4: header+=self.b3,
        with lzma.open(path,'wb',preset=3) as f:
            f.write(f'{fmt} {precision} {len(self.G)}\n'.encode())
            f.write((' '.join(hex(x) for q in header
                              for x in (q.numerator,q.denominator))+'\n').encode())
            for table in (self.P,self.C,self.G):
                f.write(encode(table[:len(self.G)]))


def verify(root,path,out=None,finite=False,prior=None):
    t=monotonic()
    m=3 if prior is None else 4
    last,plan=read_plan(path,m)
    final=max(plan)
    print('limit',last,'epochs',len(plan),'last change',final,flush=True)
    pr=Prices(root,last,prior)
    ref=Replay(root/'match5.xz',0,5,False)
    b=[[0]*NUM for _ in SCALES]
    charts=[None]*6
    count=0
    stops=list(plan)[1:]+[last+1]
    for epoch,((n,delta),end) in enumerate(zip(plan.items(),stops,strict=True),1):
        apply(b,delta)
        count+=make(charts,b,n,m=m)
        pr.advance(charts[0],n,end-1)
        pr.verify(charts,n,end-1)
        for i in range(n,min(6,end)):
            pr.match(ref,i,charts)
        if n<=10 or epoch%25==0 or end>last:
            print('through',end-1,'epoch',epoch,'charts',count,'boxes',pr.hulls,
                  'direct',pr.direct,'ties',pr.ties,'seconds',round(monotonic()-t,3),flush=True)
    if not finite:
        pr.tail(charts,final,last)
        if out:pr.save(out)
    print('maximum normalized width in units of 2^-'+str(BITS),
          max(y-x for table in (pr.P,pr.C,pr.G) for x,y in table))
    print('complete','prefix' if finite else 'all scores',flush=True)
    return pr


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('path',type=Path)
    ap.add_argument('--out',type=Path)
    ap.add_argument('--root',type=Path,default=Path('certs'))
    ap.add_argument('--finite',action='store_true')
    ap.add_argument('--four',action='store_true')
    ap.add_argument('--third-index',type=Path)
    args=ap.parse_args()
    prior=verify(args.root,args.root/'three.plan',args.third_index) if args.four else None
    verify(args.root,args.path,args.out,args.finite,prior)
