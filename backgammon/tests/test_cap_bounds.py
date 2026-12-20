import unittest
from fractions import Fraction as Q
from cap_bounds import bound, parameters, power_check, root_ceil


class CapTests(unittest.TestCase):
    def test_integer_roots(self):
        for d in (2, 3):
            for a in (0, 1, 2, 13, 10**500+237):
                n = a**d
                for x in (max(0, n-1), n, n+1):
                    y = root_ceil(x, d)
                    self.assertTrue(x <= y**d and (not y or (y-1)**d < x))

    def test_kernel_examples(self):
        for cube, up in [(2, 4123), (4, 20734), (8, 46486)]:
            n, m = 10900, 10000
            w = parameters(n, m, cube)[1]
            self.assertTrue(power_check(n, m, cube, w, up, 100000))
            self.assertFalse(power_check(n, m, cube, w, up-1, 100000))
            self.assertEqual(bound(n, m, cube, 4)[0] if cube == 2 else bound(n, m, cube, 5)[0],
                             (up, -5))

    def test_integer_cross_check(self):
        count = 0
        for cap in (1, 2, 4, 8, 16, 32, 64):
            for n, m in ((40, 9), (128, 1), (512, 63), (700, 232), (2301, 700)):
                for d in (1, 5, 39):
                    (v, e), w = bound(n, m, cap, d)
                    r = v*Q(10)**e
                    self.assertTrue(0 < r <= 1)
                    if w and (cap == 1 or r < Q(1, 2)):
                        self.assertTrue(power_check(n, m, cap, w, r.numerator, r.denominator))
                        count += 1
        self.assertGreater(count, 60)

    def test_huge_and_domain(self):
        n = 10**100
        (v, e), w = bound(11*n, 10*n, 64, 60)
        self.assertTrue(v > 0 and e < -10**90 and 0 < w < 1)
        self.assertEqual(bound(n, n, 1)[0], (5, -1))
        self.assertRaises(ValueError, bound, 100, 1, 3)
        self.assertRaises(ValueError, bound, 100, 0, 16)
        self.assertRaises(ValueError, bound, 100, 10, 16, 0)


if __name__ == '__main__':
    unittest.main()
