import unittest
from decimal import Decimal, localcontext
from fractions import Fraction as Q
from random import Random

from decay import near, log_int, enclose, checked


class Decay(unittest.TestCase):
    def test_rational_oracle(self):
        # Compare to a longer exact rational series, with the geometric
        # remainder, not the directed fixed-point recurrence in the reader.
        r = Random(672991)
        for k in (0, 1, 10, 35, 68):
            for u, v in [(1, 1), (2, 1)] + [(r.randint(137, 274), 137) for _ in range(19)]:
                z = Q(u-v, u+v)
                s = sum(2*z**d/d for d in range(1, 169, 2))
                tail = 2*z**169/(169*(1-z*z))
                a, b = near(u, v, 10**k)
                self.assertLessEqual(a, s*10**k)
                self.assertGreaterEqual(b, (s+tail)*10**k)

    def test_binary_reduction(self):
        with localcontext() as ctx:
            ctx.prec = 155
            for q in [Q(17, 5), Q(3, 2222), Q(2**179+1, 2**179), Q(3**444+4, 7**9)]:
                for v in (q, 1/q):
                    a, b = log_int(v, 10**70)
                    x = (Decimal(v.numerator)/Decimal(v.denominator)).ln()*10**70
                    self.assertLess(a, x)
                    self.assertGreater(b, x)
                    self.assertLess(b-a, 10**7)

    def test_rays(self):
        for x in (Q(0), Q(1, 3), Q(1)):
            e = enclose(x)
            self.assertEqual((e.lower, e.upper), (0, 0))
        self.assertGreater(len(checked()), 100)
        r = enclose(Q(11, 10), 32)
        self.assertGreater(r.lower, 0)
        b = enclose(2, 8)
        self.assertEqual((b.lower, b.upper), (943017, 16989904))
        self.assertEqual(enclose(1000).witness, "edge")
        for x in (Q(13, 10), Q(2), Q(13), Q(1000)):
            p, q = enclose(x, 25), enclose(x, 8)
            self.assertLessEqual(q.lower*10**17, p.lower)
            self.assertGreaterEqual(q.upper*10**17, p.upper)
            self.assertLess(p.lower, p.upper)
        with self.assertRaises(ValueError):
            enclose(-2)
        with self.assertRaises(ValueError):
            enclose(1.25)
        with self.assertRaises(ValueError):
            log_int(Q(0), 2)
