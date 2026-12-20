import unittest
from fractions import Fraction as Q
from itertools import combinations_with_replacement, product

from dance import classify, solve
from rules import START, side, plays, DICE


def independent(m, n):
    """Enumerate active sets of the two local owned equations."""
    a, b = m
    y, z = n
    t = Q(25, 18)
    c, d = Q(11*b, 18), Q(11*a, 18)
    low, high = Q(36*y-25*b, 61), Q(36*z-25*a, 61)
    def upper(l):
        return max(high, min(1, c-t*l))
    def lower(h):
        return max(low, min(1, d-t*h))
    bounds = {high, Q(1), upper(low), upper(Q(1)), (c-t*d)/(1-t*t)}
    h = max(x for x in bounds if x == upper(lower(x)))
    return lower(h), h


class DanceTests(unittest.TestCase):
    def test_detection(self):
        self.assertIsNone(classify(START))
        for d in range(1, 7):
            five = [x for x in range(1, 7) if x != d for _ in range(2)]
            a = side(*five, 25-d, 25, 25)
            b = (a, a)
            self.assertEqual(classify(b), d)
            for r in DICE:
                self.assertEqual({bool(t.steps) for t in plays(b, r)}, {d in r})
            self.assertIsNone(classify((side(*five,25),a)))
            with self.assertRaises(ValueError):
                classify((side(*five,d,d,25),)*2)

    def test_grid(self):
        for a, b, y, z in combinations_with_replacement(range(-3, 4), 4):
            m, n = (a, b), (y, z)
            roots = independent(m, n)
            for p, q in [(-2, 3), (-3, -3), (2, 2), (0, 0), (a, y)]:
                owned, other, center = solve(m, n, (p, q))
                self.assertEqual(owned, roots)
                self.assertEqual(owned.low, Q(11*y-25*other.high, 36))
                self.assertEqual(owned.low == owned.high, a == b and y == z and 97*b <= 86*y)
                for i, j in [(0, 1), (1, 0)]:
                    self.assertEqual(36*other[i], 11*m[i]-25*owned[j])
                    offer = min(1, 2*other[i])
                    self.assertEqual(36*owned[i], max(11*n[i]-25*other[j], 36*offer))
                    self.assertEqual(36*center[i], max(11*(p, q)[i]-25*center[j], 36*offer))

    def test_enclosing(self):
        pairs = tuple(combinations_with_replacement(range(-3, 4), 2))
        outer = solve(*[(-3, 3)]*3)
        for m, n, c in product(pairs[::3], repeat=3):
            for a, b in zip(outer, solve(m, n, c)):
                self.assertLessEqual(a.low, b.low)
                self.assertGreaterEqual(a.high, b.high)

    def test_inputs(self):
        for bad in [(0, 3.0), (2, 1), (-4, 0), (1, 4), (False, True)]:
            with self.assertRaises(ValueError):
                solve((0, 0), bad, (0, 0))

    def test_exact_tie_and_split(self):
        tie = solve((Q(86,100),)*2, (Q(97,100),)*2, (0,)*2)
        self.assertEqual(tie.yours.low, tie.yours.high)
        self.assertEqual(tie.yours.low, 2*tie.theirs.low)
        gap = solve((1,1),(1,1),(1,1))
        self.assertEqual(gap.yours, (Q(11,61), Q(22,61)))
        self.assertEqual(gap.center, (Q(121,1098), Q(22,61)))
        saturated = solve((3,3), (3,3), (3,3))
        self.assertEqual(saturated.yours.high, 1)
        self.assertEqual(saturated.yours.low - 2*saturated.theirs.low, Q(53,549))


if __name__ == '__main__':
    unittest.main()
