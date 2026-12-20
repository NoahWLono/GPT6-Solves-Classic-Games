from fractions import Fraction as Q
from itertools import product
from random import Random
import unittest

from local_gap import Data, region, spread, interval


def independent(s,t):
    """Enumerate candidate actions, solve simultaneous linear equations."""
    m, n, p = s.m, s.n, s.p
    M, N, q = t.m, t.n, t.p
    d = 1-p*q
    # Coefficients a,b,c of a X + b Y = c for roll, pass, take.
    left = ((d,0,n-p*M), (1,0,Q(1)), (1,2*p,2*m))
    right = ((0,d,N-q*m), (0,1,Q(1)), (2*q,1,2*M))
    out = set()
    for (a,b,c), (e,f,g) in product(left, right):
        den = a*f-b*e
        if den == 0:
            continue
        x,y = (c*f-b*g)/den,(a*g-c*e)/den
        A,B = m-p*y, M-q*x
        if x == max(n-p*B,min(1,2*A)) and y == max(N-q*A,min(1,2*B)):
            out.add((x,y))
    return sorted(out)


class Prices(unittest.TestCase):
    def test_asymmetric(self):
        x = region(4,*[interval('69/100')]*2)
        y = region(5,*[interval('31/20')]*2)
        self.assertEqual(x[0].roots(y[0]),[(Q(1,4),Q(3,5)),(Q(61,190),Q(381,760)),(Q(1,2),Q(3,10))])
        self.assertEqual(spread(x,y),(Q(1,4),)*2)
        self.assertEqual(spread(y,x),(Q(3,10),)*2)
        x = region(4,*[interval('0.685..0.695')]*2)
        y = region(5,*[interval('1.545..1.555')]*2)
        self.assertEqual(spread(x,y),(Q(47,200),Q(53,200)))
        self.assertEqual(spread(y,x),(Q(57,200),Q(63,200)))

    def test_rejections(self):
        for v in ('', '4', '-3..-4', '2..1', '2..2..2'):
            with self.assertRaises(ValueError):
                interval(v)
        for i,m,n in ((7,0,0),(6,1,1),(5,3,2)):
            with self.assertRaises(ValueError):
                region(i,(m,m),(n,n))
        z = Data(Q(1), Q(0), Q(0))
        with self.assertRaises(ValueError):
            z.roots(z)
        q = Data(Q(1,2), Q(1,2), Q(1,2))
        with self.assertRaisesRegex(ValueError, 'continuum'):
            q.roots(q)

    def test_active_sets(self):
        rng = Random(625324)
        for i,j in product(range(7), repeat=2):
            if min(i,j)==6:
                continue
            for _ in range(10):
                def create(faces):
                    a,b,c,d = sorted(Q(rng.randint(-60,60),20) if faces<6 else Q(0) for _ in range(4))
                    return region(faces,(a,c),(b,d))
                x,y = create(i),create(j)
                low,high = spread(x,y)
                for s,t in product(x,y):
                    roots = s.roots(t)
                    self.assertEqual(roots, independent(s,t))
                    self.assertTrue(low <= roots[-1][0]-roots[0][0] <= high)
                    if len(roots)>1:
                        self.assertIn(sorted([i,j]),[[4,5],[5,5]])
                        self.assertLessEqual(roots[-1][0]-roots[0][0],Q(1,2))


if __name__ == '__main__':
    unittest.main()
