"""Certified three-away queries for one original checker at any score."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path
import lzma

from award_rows import NUM,INDEX,ROLLS,STATES
from check_mini import check,dest
from check_three import NAMES,SCALES,contexts,make,read_plan,traces
from post_query import DecimalBound,apply_power,matvec,decimal


def read_index(path):
    with lzma.open(path,'rb') as f:
        fmt,width,length=f.readline().split()
        bits,count=int(width),int(length)
        check(fmt==b'third-v2' and bits==144,'index version')
        a=iter(int(x,16) for x in f.readline().split())
        coeff=[Q(x,y) for x,y in zip(a,a)]
        check(len(coeff)==14,'coefficients')
        body=f.read()
        check(len(body)==count*60,'index size')
        return bits,count,coeff,body


class Index:
    def __init__(self,root):
        self.last,self.plan=read_plan(root/'three.plan')
        self.bits,self.count,data,self.body=read_index(root/'third.index.xz')
        check(self.count==self.last+1 and self.last>=max(self.plan)+29,'index length')
        self.r,self.loss=data[:2]
        self.h,self.d=data[2:8],data[8:14]
        self.matrix=[self.h+[self.loss*t for t in self.d]]
        def unit(j):
            return [Q(int(i==j)) for i in range(12)]
        self.matrix.extend(unit(j) for j in range(5))
        self.matrix.append([Q(0)]*6+self.h)
        self.matrix.extend(unit(j) for j in range(6,11))

    def value(self,t,i,upper):
        check(0<=i<self.count and 0<=t<3,'key')
        k=20*(self.count*t+i)
        return Q(int.from_bytes(self.body[k:k+20],'little')+2*int(upper),1<<self.bits)

    def window(self,n,calc):
        def cast(q):
            if q<=1:return calc.convert(q)
            s=calc.prec+4
            return calc.normalize(calc.div(q.numerator*10**s,q.denominator),-s)
        def product(x,y):
            return calc.normalize(x[0]*y[0],x[1]+y[1])
        def decay(k):
            x=cast(1/self.r)
            result=(1,0)
            while k:
                if k&1:result=product(result,x)
                k>>=1
                if k:x=product(x,x)
            return result
        def v(t,k):return self.value(t,k,calc.upper)
        if n<=self.last:
            z=decay(n)
            def price(t,lag):
                if lag>=n:return (1,0)
                return product(cast(v(t,n-lag)*self.r**lag),z)
            result={j:price(2,j) for j in range(25)}
            result[-1],result[-2]=price(0,0),price(1,0)
            return result

        # Twelve coordinates advance G and P in one transition.
        # Stop at n-24, then read the last 24 reward lags in order.
        start=self.last-23
        z=decay(start)
        vec=[product(cast(v(t,start-j)*self.r**j),z) for t in (2,0) for j in range(6)]
        A=[list(map(cast,row)) for row in self.matrix]
        vec=apply_power(A,n-24-start,vec,calc.inner)
        out={24:vec[0]}
        for j in range(23,-1,-1):
            if j==0:
                out[-2]=calc.inner(list(map(cast,self.d)),vec[6:])
            vec=matvec(A,vec,calc.inner)
            out[j]=vec[0]
        out[-1]=vec[6]
        return out

    def bounds(self,n,rows,digits):
        check(n>=2 and 1<=digits<=40,'n>=2 and 1..40 displayed significant digits')
        results={}
        for upper in (False,True):
            calc=DecimalBound(digits+len(str(n))+12,upper)
            window=self.window(n,calc)
            for name,expression in rows.items():
                if expression is None:
                    v=window[0]
                else:
                    labels,weights,d=expression
                    v=calc.inner([window[j] for j in labels],
                                 [calc.convert(Q(q,d)) for q in weights])
                v=DecimalBound(digits,upper).normalize(*v)
                if upper and v[0] and len(str(v[0]))+v[1]>=1:v=(1,0)
                results.setdefault(name,[]).append(v)
        return results


def row(chart,p,board,roll):
    """Price and selected successor conditional on a specified roll."""
    i=INDEX[p,board]
    j=ROLLS.index(tuple(sorted(roll)))
    choices=sorted(dest(*board,*roll))
    x,y=choice=choices[(chart.actions[i]>>j)&1]
    if y:
        q=chart.db[INDEX[1-p,choice]]
    else:
        award=(1-2*p)*chart.stake*(2+(x>=19))
        q=tuple(chart.den*int(l==award) for l in chart.labels)
    return (chart.labels,q,chart.den),choice


def policy(index,n,k,p,board,roll=None):
    check(n>=2 and k in contexts(n) and (p,board) in INDEX,'unavailable three-away context')
    check(roll is None or tuple(sorted(roll)) in ROLLS,'roll')
    bits=traces(index.plan,n)
    layers=[None]*len(NAMES)
    make(layers,bits,n,True,k)
    c=layers[k]
    i=INDEX[p,board]
    selected=bits[k][i]
    def price(z):
        return c.labels,z,c.den
    prices={'before roll':price(c.db[i]),'roll without offering':price(c.raw[i])}
    text=[]
    if i in c.cube:
        drop,take=c.cube[i]
        prices['pass'],prices['take']=price(drop),price(take)
        text.append(('double' if selected&(1<<21) else 'roll')+
                    (', take if offered' if selected&(1<<22) else ', pass if offered'))
    else:
        text.append('roll, no offer legal')
    if roll is not None:
        prices['conditional roll'],dest1=row(c,p,board,roll)
        text.append('if rolling (opponent,mover) '+str(dest1))
        if i in c.cube:
            prices['conditional after take'],dest2=row(c.children[p],p,board,roll)
            text.append('after take (opponent,mover) '+str(dest2))
    return text,prices


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('n',type=int)
    ap.add_argument('--root',type=Path,default=Path('certs'))
    ap.add_argument('--tier',choices=NAMES,default='center')
    ap.add_argument('--leader-rolls',action='store_true')
    ap.add_argument('--board',type=int,nargs=2)
    ap.add_argument('--dice',type=int,nargs=2)
    ap.add_argument('--digits',type=int,default=16)
    a=ap.parse_args()
    ind=Index(a.root)
    print('first side match probability,',a.n,'away versus three-away')
    if a.board:
        lines,rows=policy(ind,a.n,NAMES.index(a.tier),int(a.leader_rolls),
                          tuple(a.board),tuple(a.dice) if a.dice else None)
        for s in lines:print(s)
    else:
        check(a.tier=='center' and not a.leader_rolls and not a.dice,'use --board for a turn')
        rows={'opening':None}
    for key,pair in ind.bounds(a.n,rows,a.digits).items():
        print(key,'['+', '.join(map(decimal,pair))+']')


if __name__=='__main__':
    main()
