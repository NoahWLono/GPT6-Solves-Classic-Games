import unittest
from fractions import Fraction as Q
from lone import Chart, order
from rules import plays, side, DICE


class LoneTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.c = Chart()

    def test_facets(self):
        c = self.c
        self.assertEqual(int(10**16*c.lower), 7051264899904761)
        self.assertEqual(int(10**16*c.upper), 17147501213777757)
        self.assertEqual(c.value(25, 7, 1, c.lower), c.value(17, 7, 1, c.lower))
        self.assertEqual(c.value(25, 6, 1, c.upper), c.value(13, 6, 1, c.upper))
        for p, q in [(1, c.lower-Q(1, 10**50)), (1, c.upper+Q(1, 10**50)),
                     (-1, -1), (0, 1)]:
            with self.assertRaises(ValueError):
                c.value(24, 24, p, q)
        self.assertEqual(c.value(24, 24, 0, 0), 0)
        self.assertEqual(c.post(13, 13, 1, 6)[0], ((6, 13), (1, 7)))
        self.assertEqual(c.post(10, 17, 2, 1)[0], ((2, 10), (1, 8)))

    def test_all_rolls(self):
        c = self.c
        # Verify both extreme schedules. All interior identities and
        # inequalities follow by taking nonnegative linear combinations.
        prices = (c.lower, c.upper)
        charts = {q: {s: c.value(*s, 1, q) for s in c.single} for q in prices}
        for x, y in c.single:
            totals = dict.fromkeys(prices, Q(0))
            for d, e in DICE:
                path, z, w = order(x, y, d, e)
                legal = plays((side(x), side(y)), (d, e))
                result = (side(z) if z else side(), side(w))
                self.assertIn((path, result), legal)
                for q in prices:
                    def reward(a, b):
                        j = b.index(1, 1)
                        return (q if j >= 19 else Q(1)) if a[0] == 15 else -charts[q][j, a.index(1, 1)]
                    got = reward(*result)
                    self.assertEqual(got, max(reward(*t.result) for t in legal))
                    totals[q] += got
            for q in prices:
                self.assertEqual(totals[q], 36*charts[q][x, y])
