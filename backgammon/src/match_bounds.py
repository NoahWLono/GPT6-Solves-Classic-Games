"""Rigorous opening bounds for the standard fifteen-checker match.

Both inputs are positive distances to win, before the Crawford game.
The optional p interval is a hypothesis about 1/t. Always report the
unconditional result separately. No numerical value of t is assumed.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from post_query import DecimalBound,decimal
from strip_query import cap,complement,largest
from check_mini import check

HALF=Q(1,2)
ONE=(1,0)
WORK=10000


def numerator(n,b):
    """DoubleSix.Contest.count. Returns 2**(n+b)*R(1/2,n,b+1)."""
    check(n>=1 and b>=0,'count domain')
    z=choose=1
    for i in range(1,b+1):
        choose=choose*(n+i-1)//i
        z=2*z+choose
    return z


def dyadic(n,m):
    """Exact endpoint of the parameter-free bound, as a dyadic fraction."""
    check(min(n,m)>0,'positive scores')
    d=n+m-1
    if m<=n:
        return numerator(n,m-1),d
    return (1<<d)-numerator(m,n-1),d


def sixth(n):
    return (n+5)//6


def exact(n,m):
    check(n>=1 and m>=1,'positive scores')
    if n==m:return (1,1),(1,1)
    return dyadic(n,sixth(m)),dyadic(sixth(n),m)


class Directed(DecimalBound):
    def cast(self,x):
        if x<=1:return self.convert(x)
        s=self.prec+2
        return self.normalize(self.div(x.numerator*10**s,x.denominator),-s)

    def product(self,x,y):
        return self.normalize(x[0]*y[0],x[1]+y[1])

    def power(self,x,n):
        check(n>=0 and x>=0,'unsigned power')
        v=self.cast(x)
        z=ONE
        while n:
            if n&1:z=self.product(z,v)
            n>>=1
            if n:v=self.product(v,v)
        return z

    def tail(self,p,n,m):
        """Binomial mass through m-1 failures, bounded at the mode.

        For i=m-1 and N=n+i, at failure probability i/N, the i-th
        term is largest, between 1/(N+1) and 1. The likelihood ratio
        on 0..i is largest at i if i/N <= 1-p.
        """
        i=m-1
        if not i:return self.power(p,n)
        N=n+i
        if self.upper and Q(i,N)>1-p:return ONE
        b=self.product(self.power(p*N/n,n),self.power((1-p)*N/i,i))
        return cap(b) if self.upper else self.product(b,self.cast(Q(1,N+1)))

    def direct(self,p,n,m,limit=WORK):
        if m>limit:return self.tail(p,n,m)
        if p==HALF:
            # Multiplication by a very small power is performed after
            # casting the numerator, with no allocation of the denominator.
            count=numerator(n,m-1)
            return cap(self.product(self.integer(count),self.power(HALF,n+m-1)))
        term=total=ONE
        for j in range(1,m):
            term=self.product(term,self.cast((1-p)*(n+j-1)/j))
            total=self.inner([total,term],[ONE,ONE])
        return cap(self.product(self.power(p,n),total))

    def integer(self,n):
        # Use a power of two to avoid Python's decimal conversion limit
        # when n contains thousands of digits. Retain directed rounding.
        r=max(0,n.bit_length()-4*self.prec)
        if not r:return self.normalize(n,0)
        z=self.div(n,1<<r)
        return self.product(self.normalize(z,0),self.power(Q(2),r))

    def race(self,p,n,m,limit=WORK):
        check(0<p<1 and min(n,m)>0,'race domain')
        if p==HALF and n==m:return (5,-1)
        if m>n and p>=HALF:
            # Complement only when it cannot cause relative cancellation.
            z=Directed(self.prec,not self.upper).direct(1-p,m,n,limit)
            return self.normalize(*complement(z,self.prec,self.upper))
        return self.direct(p,n,m,limit)


def smaller(a,b):
    if not a[0] or not b[0]:return (0,0)
    x,y=map(lambda z:len(str(z[0]))+z[1],(a,b))
    if x!=y:return a if x<y else b
    e=min(a[1],b[1])
    return min(a[0]*10**(a[1]-e),b[0]*10**(b[1]-e)),e


def additional(n,m,p0,p1,lo,hi):
    """Conditional on p0<=1/t<=p1, no floating-point inputs."""
    a=(1-p1**6)*(1-p1**2)/6
    # p0**(n+5)/2 times a truncated negative binomial sum.
    mult=lo.product(lo.cast(p0**5/2),lo.power(p0/(1-a),n))
    lower=lo.product(mult,lo.race(1-a,n,sixth(m)))
    upper=hi.race(p1,n,m)
    return lower,upper


def bounds(n,m,digits=18,price=None):
    check(n>=1 and m>=1 and 1<=digits<=300,'positive scores and 1..300 digits')
    if price:
        a,b=price
        check(HALF<=a<=b<1 and a**6<=HALF,'impossible range for reciprocal root')
    if n==m:return (5,-1),(5,-1)
    if n<m:
        x,y=bounds(m,n,min(digits+1,300),price)
        return complement(y,digits,False),complement(x,digits,True)
    prec=digits+len(str(n))+16
    lo,hi=Directed(prec,False),Directed(prec,True)
    x=lo.race(HALF,n,sixth(m))
    y=hi.race(HALF,sixth(n),m)
    if price:
        a,b=price
        l,r=additional(n,m,a,b,lo,hi)
        i,j=additional(m,n,a,b,lo,hi)
        x=largest(largest(x,l),complement(j,prec,False))
        y=smaller(smaller(y,r),complement(i,prec,True))
    x=Directed(digits,False).normalize(*x)
    y=cap(Directed(digits,True).normalize(*y))
    check(smaller(x,y)==x or largest(x,y)==y,'inconsistent input price interval')
    return x,y


def joint_dyadic(n,m):
    """Intersect fair-series, jump, order, and Crawford bounds exactly."""
    check(min(n,m)>0,'positive scores')
    if n==m:return HALF,HALF
    if n<m:
        a,b=joint_dyadic(m,n)
        return 1-b,1-a
    (a,i),(b,j)=exact(n,m)
    v,d=dyadic(n,m)
    lo=max(Q(v,1<<(d+1)),Q(a,1<<i))
    hi=min(HALF,Q(b,1<<j))
    if m==1:hi=min(hi,Q(1,1<<(1+sixth(max(0,n-3)))))
    return lo,hi


def combined(n,m,digits=18,price=None):
    """Directed estimates also for scores too large to expand the numerator."""
    check(n>=1 and m>=1 and 1<=digits<=300,'positive scores and 1..300 digits')
    if n<m:
        a,b=combined(m,n,min(300,digits+1),price)
        return complement(b,digits,False),complement(a,digits,True)
    x,y=bounds(n,m,digits,price)
    if n==m:return x,y
    prec=digits+len(str(n))+16
    lo,hi=Directed(prec,False),Directed(prec,True)
    x=largest(x,lo.product((5,-1),lo.race(HALF,n,m)))
    y=smaller(y,(5,-1))
    if m==1:y=smaller(y,hi.power(HALF,1+sixth(max(0,n-3))))
    return Directed(digits,False).normalize(*x),Directed(digits,True).normalize(*y)


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument('n',type=int)
    ap.add_argument('m',type=int)
    ap.add_argument('--digits',type=int,default=18)
    ap.add_argument('--combine',action='store_true',help='intersect the score and reflected bounds')
    ap.add_argument('--exact',action='store_true',
                    help='also emit exact dyadic endpoints, needs space linear in the scores')
    ap.add_argument('--p-range',nargs=2,type=Q,metavar=('LOW','HIGH'),
                    help='hypothetical bracket for 1/t as decimal numbers or fractions')
    a=ap.parse_args()
    def display(v):
        return '['+', '.join(map(decimal,v))+']'
    print('standard fresh match probability, first side',a.n,'away against',a.m,'away')
    reader=combined if a.combine else bounds
    print('unconditional',display(reader(a.n,a.m,a.digits)))
    if a.exact and a.combine:
        print('exact endpoints',*(f'{hex(r.numerator)}/2^{r.denominator.bit_length()-1}'
                                  for r in joint_dyadic(a.n,a.m)))
    elif a.exact:
        print('exact endpoints',' '.join(f'{hex(z)}/2^{k}' for z,k in exact(a.n,a.m)))
    if a.p_range:
        l,r=a.p_range
        print('conditional on',l,'<= 1/t <=',r,display(reader(a.n,a.m,a.digits,a.p_range)))


if __name__=='__main__':
    main()
