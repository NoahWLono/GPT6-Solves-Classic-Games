"""Integer and fractional replay for the geometric series of stake comparisons."""
from fractions import Fraction as Q
import unittest

from check_rates import read, verify
from rate_query import best, candidates, order


class Rates(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.catalog = read()

    def test_integer_crosscheck(self):
        self.assertEqual(len(self.catalog), 68)
        for (a, b), (w, plan) in self.catalog.items():
            def test(x, y, z, j, k):
                left = x*(a+1)**j*(b+1)**k+y*a**j*b**k
                self.assertLessEqual(left, z*a**j*(b+1)**k)
            self.assertLessEqual((a+1)**6, 2*a**6)
            x = y = w
            z = w+w
            for i, (t, paid) in enumerate(plan):
                s = 1 << i
                self.assertLessEqual(t, y)
                test(y-t, paid, z, s, 0)
                for f in (1, 2, 3):
                    j = f*s
                    test(x, y, z, j, j)
                    test(y, x, z, j, j)
                    if i+1 == len(plan):
                        test(x, t, paid, j, 2*j)
                        test(t, x, paid, 2*j, j)
                    elif i:
                        test(x, 0, z, j, 0)
                        test(y, 0, z, 2*j, 0)
                x, y, z = t, x, paid

    def test_decimal(self):
        for n, m in ((3, 1), (122, 46), (1000, 500), (150, 500)):
            for digits in (2, 18, 64):
                values = list(candidates(n, m, digits, self.catalog))
                for (v, e), (a, b) in values:
                    ref = Q(a, a+1)**n*Q(b+1, b)**(m-1)
                    self.assertLessEqual(ref, v*Q(10)**e)
                small, _ = best(n, m, digits, self.catalog)
                self.assertEqual(order(small), min(order(s) for s, _ in values))
                self.assertEqual(small[0]*Q(10)**small[1], min(v*Q(10)**e for (v, e), _ in values))
        (v, e), _ = best(13*10**19, 10**20, 25, self.catalog)
        self.assertGreater(v, 0)
        self.assertLess(e, -10**12)

    def test_failed(self):
        for (a, b), (w, plan) in self.catalog.items():
            for bad in ([(0, 2*w+1)]+plan[1:], plan[:-1]+[(w+1, w)],
                        plan[:-1]+[(0, 0)], plan[:1]):
                with self.assertRaises(ValueError):
                    verify(a, b, w, bad)


if __name__ == '__main__':
    unittest.main()
