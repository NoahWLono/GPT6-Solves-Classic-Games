import unittest
from fractions import Fraction as Q
from math import comb

from critical import bank, lower


class CriticalTest(unittest.TestCase):
    def test_sums(self):
        for r in (Q(1), Q(21, 20), Q(549, 500), Q(2)):
            p = r/(r+1)
            g = [[Q(i == 0) for _ in range(13)] for i in range(19)]
            for n in range(1, 19):
                for m in range(1, 13):
                    g[n][m] = p*g[n-1][m] + (1-p)*g[n][m-1]
            for n in range(19):
                for m in range(13):
                    h = bank(n, m, r)
                    self.assertEqual(h, r*sum(g[n][1:m+1]))
                    self.assertGreaterEqual(h, r*m-n)
                    self.assertLessEqual(h, r*m)
                    if n and m:
                        hit = comb(n+m-1, n)*p**n*(1-p)**(m-1)
                        self.assertEqual(h, (r*m-n)*g[n][m] + n*hit)
                        self.assertEqual(bank(n-1, m, r)-h, g[n][m])
                        self.assertEqual(h-bank(n, m-1, r), r*g[n][m])

    def test_boundary(self):
        for n, m in [(1, 1), (20, 20), (21, 20), (105, 100), (109, 100)]:
            r = Q(n, m)
            hit = Q(comb(n+m, n) * n**n * m**m, (n+m)**(n+m))
            f = lower(n, m, r)
            self.assertEqual(14*f, hit)
            self.assertGreaterEqual((56*m*f)**2, m-1)

    def test_bad_inputs(self):
        for case in ((0, 1, Q(1)), (1, 0, Q(1)), (3, 1, Q(1, 2)), (10, 9, Q(3))):
            with self.assertRaises(ValueError):
                lower(*case)
