import unittest
from math import gcd
from random import Random
from reconstruct import candidate,horner,Residues,P


class Reconstruction(unittest.TestCase):
    def test_projection(self):
        g=Random(257)
        for bits in (1,12,100,300,1000,5000,22000):
            for sign in (-1,1):
                d=g.getrandbits(bits)+1
                if d%P==0:d+=1
                n=sign*g.randrange(-d,d+1)
                m=P**((2*bits+170)//14)
                self.assertEqual(candidate(n*pow(d,-1,m)%m,m),d//gcd(n,d))

    def test_radix_and_center(self):
        g=Random(294)
        for count in (1,40,200,510):
            m=P**count
            r=Residues(m)
            ds=[g.randrange(P) for _ in range(count)]
            self.assertEqual(horner(ds),sum(x*P**i for i,x in enumerate(ds)))
            for x in (0,m//2,m//2+1,m,m*m-1,g.randrange(m*m)):
                self.assertEqual(r.center(x),(x+m//2)%m-m//2)
