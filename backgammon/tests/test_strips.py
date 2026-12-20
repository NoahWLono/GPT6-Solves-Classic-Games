"""Cross-check independent bounded queries and long-match phase decisions."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import unittest

from strip_query import bounds, future, complement
from check_mini import Replay
from check_strip_profiles import Band
from check_post_rate import Independent
from post_query import Query

ROOT = Path('certs')


def fraction(x):
    return x[0] * Q(10)**x[1]


class StripTest(unittest.TestCase):
    def test_small(self):
        ref = Replay(ROOT/'match5.xz',0,5,False)
        for a in range(1,6):
            for b in range(1,6):
                lo,hi = map(fraction,bounds(ROOT,a,b,12))
                x = (1+ref.fresh(a,b,0))/2
                self.assertTrue(0 <= lo <= x <= hi <= 1, (a,b,lo,x,hi))

    def test_binomial_arithmetic(self):
        for n,m in [(33,4),(121,12),(730,7),(710,80)]:
            pdf = Query(ROOT,n)
            p = pdf.exact(next(pdf.lookup())[1])
            q = (m-1)//2
            L = sum(Q(comb(n//6,i),108**i) for i in range(q+1))
            real = max(p, p*L*31/50), min(1,p*comb(n+q,q))
            lo,hi = map(fraction,bounds(ROOT,n,m,20,True))
            self.assertTrue(0 < lo <= real[0] <= real[1] <= hi <= 1)
            a,b = map(fraction,bounds(ROOT,m,n,20,True))
            self.assertTrue(0 <= a <= 1-real[1] <= 1-real[0] <= b <= 1)

    def test_three_four(self):
        for n,m in [(33,4),(121,3),(176002,4)]:
            lo,hi = map(fraction,bounds(ROOT,n,m,20))
            a,b = map(fraction,bounds(ROOT,n,m,20,True))
            self.assertTrue(a < lo <= hi < b)
            x,y = map(fraction,bounds(ROOT,m,n,20))
            self.assertTrue(x <= 1-lo and 1-hi <= y and y-x <= Q(2,10**20))

    def test_directed_round(self):
        for d in (1,5,42):
            for x in ((0,0),(1,0),(1,-1000),(7315,-4)):
                for upper in (True,False):
                    v = fraction(complement(x,d,upper))
                    self.assertLessEqual((-1 if upper else 1)*(v+fraction(x)-1), 0)

    def test_asymptotic(self):
        def response(m):
            return list(future(ROOT,m,1,'center',1,(4,22),(3,1)))[2]
        self.assertIn('would pass',response(778))
        self.assertIn('would take',response(780))
        self.assertIn('would take',response(3))
        self.assertIn('roll/pass',list(future(ROOT,3,1<<400,'trailer',0,(25,25),None))[2])
        with self.assertRaises(ValueError):
            list(future(ROOT,3,1,'trailer',0,(25,25),None))

    def test_bad_policy(self):
        r = Independent(ROOT/'post1.rate.xz')
        c = Band(ROOT/'profiles',1,r)
        c.db[2,0,(24,24)] = c.unit[-2]
        with self.assertRaises(ValueError):
            c.row(2,0,(24,24))


if __name__ == '__main__':
    unittest.main()
