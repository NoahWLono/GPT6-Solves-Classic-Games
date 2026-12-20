"""Score-only estimates for the full standard opening.

The independent reference uses binomial probabilities at a fixed number
of trials, including the complement, without the production recurrence.
"""
import unittest
from math import comb
from fractions import Fraction as Q
from match_bounds import Directed,exact,bounds,additional,HALF


def trial(p,n,m):
    d=n+m-1
    return sum(comb(d,j)*p**(d-j)*(1-p)**j for j in range(m))


def real(x):
    q,e=x
    return q*Q(10)**e


class Bounds(unittest.TestCase):
    def test_integer(self):
        for n in range(1,31):
            for m in range(1,31):
                l,u=(Q(z,1<<k) for z,k in exact(n,m))
                if n==m:
                    self.assertEqual((l,u),(HALF,HALF))
                else:
                    self.assertEqual(l,trial(HALF,n,(m+5)//6))
                    self.assertEqual(u,trial(HALF,(n+5)//6,m))
                for digits in (2,18):
                    a,b=map(real,bounds(n,m,digits))
                    self.assertTrue(0<=a<=l<=u<=b<=1,(n,m,a,l,u,b))

    def test_decimal(self):
        for p in (HALF,Q(37,100),Q(80,97),Q(9,10)):
            for n,m in ((1,7),(3,2),(18,5),(28,29),(100,99),(5,100),(190,1)):
                ref=trial(p,n,m)
                for limit in (0,11,100):
                    a,b=(real(Directed(20,r).race(p,n,m,limit)) for r in (False,True))
                    self.assertTrue(0<=a<=ref<=b<=1,(p,n,m,a,ref,b))

    def test_conditional(self):
        for n,m in [(1000,4),(7,1),(7,6),(4,23),(100,23),(49,31)]:
            a,b=Q(60,100),Q(72,100)
            p=Q(7,10)
            t=(1-p**6)*(1-p**2)/6
            ref=p**(n+5)/2*sum(comb(n+i-1,i)*t**i for i in range((m-1)//6+1))
            hi=trial(p,n,m)
            l,u=map(real,additional(n,m,a,b,Directed(30,False),Directed(30,True)))
            self.assertTrue(l<=ref<=hi<=u)
            l,u=map(real,bounds(n,m,20))
            x,y=map(real,bounds(n,m,20,(a,b)))
            self.assertTrue(l<=x<=y<=u)

    def test_large(self):
        x,y=bounds(10**22,4,30)
        self.assertTrue(x[1]<y[1]<-10**20 and x[0]>0)
        x,y=bounds(10**20,10**18,15)
        self.assertTrue(x[1]<y[1]<-10**16 and x[0]>0)
        # More than 4300 digits in an exact numerator.
        z=5**13000+23
        lo,hi=(real(Directed(21,r).integer(z)) for r in (False,True))
        self.assertTrue(lo<=z<=hi)

    def test_bad(self):
        for p in [(Q(1,5),Q(7,10)),(Q(9,10),Q(9,10)),(Q(3,5),Q(1,2))]:
            with self.assertRaises(ValueError):
                bounds(17,4,15,p)
        with self.assertRaises(ValueError):
            bounds(-1,2)


if __name__=='__main__':unittest.main()
