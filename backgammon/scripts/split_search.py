"""Propose stronger long-score bounds. Accept only integer-verified results."""
from argparse import ArgumentParser
from fractions import Fraction
from math import expm1, log1p
from pathlib import Path
from sys import path

import numpy as np
from scipy.optimize import linprog

path.insert(0,str(Path(__file__).resolve().parents[1]/'src'))
from check_split import verify

# Use the same high precision in the unit-price and coefficient columns.
W=2**224


def trial(A, B, k):
    if k<2 or (1<<k)/A>0.85 or B<=0:
        return None
    # Each level normalizes its mass by a geometric factor. z holds the
    # excess above x+y, in units of (s/A) times that level's mass scale.
    n=3*k+2
    basis=np.eye(n)
    one,slack=basis[0],basis[-1]
    x=y=one
    z=0*one
    rows=[]
    bounds=[(0,None)]*(n-1)
    bounds[-1]=(None,None)
    variables=[]
    scale=1.5
    for i in range(k):
        f=(1<<i)/A
        g=[expm1(log1p(1/A)*(1<<i)*j)/f for j in range(7)]
        l=[expm1(-log1p(1/B)*(1<<i)*j)/f for j in range(7)]
        a,b,w=basis[3*i+1:3*i+4]/scale
        bounds[3*i+2]=(None,None)
        if not i:
            b=x
            rows.append((y-a)*g[1]+2*w-z+slack)
        if i+1==k:
            b=w=0*one
        rows.extend([a-y,b-x])
        for j in [1,2,3]:
            rows.extend([x*g[j]+y*l[j]-z+slack,x*l[j]+y*g[j]-z+slack])
            if not i:
                continue
            if i<k-1:
                rows.extend([f*(x*g[j]-z+slack)-y, f*(y*g[2*j]-z+slack)-x])
                left,right,passage=x-b,y-a,0
            else:
                left,right,passage=x,a,(y-a)*g[1]
            rows.extend([left*g[j]+right*l[2*j]+2*w+passage-z+slack,
                         left*l[j]+right*g[2*j]+2*w+passage-z+slack])
        variables.append((a,b))
        x,y,z=scale*a,scale*b,scale*w
    mat=np.array(rows)
    res=linprog(-slack[1:],A_ub=mat[:,1:],b_ub=-mat[:,0],bounds=bounds,method='highs',
                options={'primal_feasibility_tolerance':1e-9,'dual_feasibility_tolerance':1e-9})
    if not res.success or res.fun>=-1e-8:
        return None
    values=np.r_[1,res.x]
    pairs=[(W,W)]
    for i,(a,b) in enumerate(variables):
        x,y=pairs[-1]
        pairs.append((max(0,min(y,round(W*(a@values)/scale**i))),
                      max(0,min(x,round(W*(b@values)/scale**i)))))
    return pairs


def make(A,B,k):
    pairs=trial(A,B,k)
    if not pairs:
        return None
    def upper(q):
        return -(-q.numerator//q.denominator)
    P=Fraction(upper(W*Fraction(A+1,A)),W)
    L=Fraction(upper(W*Fraction(B,B+1)),W)
    powers=[]
    for i in range(k):
        powers.append(([P**j for j in range(7)],[L**j for j in range(7)]))
        P,L=Fraction(upper(W*P*P),W),Fraction(upper(W*L*L),W)
    groups=[]
    z=0
    for i in reversed(range(k)):
        g,l=powers[i]
        x,y=pairs[i]
        a,b=pairs[i+1]
        def amount(x,y,m):
            return upper(max(max(x*g[f]+y*l[m*f],x*l[f]+y*g[m*f]) for f in (1,2,3)))
        ordinary=amount(x,y,1)
        if i==k-1:
            u=amount(x,a,2)
            groups.append((a,0,u,0))
            z=max(ordinary,u+upper((y-a)*g[1]))
        elif i:
            u=amount(x-b,y-a,2)
            groups.append((a,b,u,z))
            z=max(ordinary,z+u,upper(max(x*g[3],y*g[6])))
        else:
            groups.append((a,x,0,z))
            z=max(ordinary,z+upper((y-a)*g[1]))
    if z>2*W:
        return None
    groups.reverse()
    verify(A,B,W,groups)
    return groups


def find(A,k):
    lo,hi=3*A//10,A
    if not trial(A,lo,k):return None
    for _ in range(20):
        if lo+1>=hi:break
        mid=(lo+hi)//2
        if trial(A,mid,k):lo=mid
        else:hi=mid
    for decrease in (0,max(1,A//10**6),max(1,A//10**4)):
        B=lo-decrease
        rows=make(A,B,k)
        if rows:
            return (B,rows)
    return None


def line(A,B,groups):
    return ' '.join(map(str,[A,B,W,*[v for row in groups for v in row]]))


def candidates():
    # For a fixed A and positive m-1 a larger B is always at least as useful.
    for A in (45,50,55,60,64,70,75,80,84,88,92,96,100,105,110,115,120,125,
              135,145,160,175,190,205,220,240,260,285,315,350,390,435,490,
              550,625,700,800,900,1024,1200,1400,1650,2000,2400,2900,3500,
              4200,5000,6000,7500,9300,11500,15000,20000,26000,34000,45000,
              60000,80000,110000,150000,200000,300000,450000,700000,1000000):
        yield A, range(max(3,A.bit_length()-8), max(4,A.bit_length()-3))
    for e in (21,22,23,25,27,29,31,33,35,38,41,45,49,54,60,67,79,103,127,167,191):
        yield 2**e, (e-7,)


def main():
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--one',type=int,nargs=3,metavar=('A','B','DEPTH'))
    args=parser.parse_args()
    if args.one:
        A,B,k=args.one
        groups=make(A,B,k)
        if not groups:parser.error('no verified proposal')
        print(line(A,B,groups))
        return
    for A,sizes in candidates():
        best=None
        for k in sizes:
            pairs=find(A,k)
            if pairs and (best is None or pairs[0]>best[0]):
                best=pairs
        if best:
            print(line(A,*best),flush=True)


if __name__=='__main__':
    main()
