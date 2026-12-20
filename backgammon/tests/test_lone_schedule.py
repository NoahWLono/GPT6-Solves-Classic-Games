import unittest
from fractions import Fraction as Q
from lone import order
from lone_schedule import Schedule
from check_mini import dest, dice, positions


class ScheduleTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.db = Schedule()

    def test_peak_and_outside(self):
        db = self.db
        for pay in db.peak():
            self.assertEqual(db.margins(pay), (0, 0))
            a, b, c, d = pay
            delta = Q(1, 10**30) if b+d > 0 else -Q(1, 10**30)
            with self.assertRaises(ValueError):
                db.value(3, 18, 1, (a, b+delta, c, d+delta))
        self.assertFalse(db.supports((1, 2, -1, -2)))
        self.assertTrue(db.supports((0, 0, 0, 0)))
        self.assertTrue(db.supports((4, 4, 4, 4)))

    def test_probabilities(self):
        db = self.db
        for x, y in positions:
            probs = db.distribution(x, y)
            self.assertEqual(sum(probs), 1)
            self.assertGreaterEqual(min(probs), 0)
            for turn in (0, 1):
                self.assertEqual(db.value(x, y, turn, (2, 3, -2, -3)),
                                 (-1)**turn*db.chart.ordinary[x, y])
            total = [0]*4
            for d, e in dice:
                _, z, w = order(x, y, d, e)
                if z:
                    for i, v in enumerate(db.distribution(w, z, 1)):
                        total[i] += v
                else:
                    total[w >= 19] += 1
            self.assertEqual(tuple(total), tuple(36*q for q in probs))

    def test_asymmetric_rays(self):
        db = self.db
        for pay in db.peak():
            prices = {(x, y, turn): db.value(x, y, turn, pay)
                      for x, y in positions for turn in (0, 1)}
            for (x, y, turn), val in prices.items():
                total = 0
                for d, e in dice:
                    def amount(w, z):
                        return prices[w, z, 1-turn] if z else pay[turn*2+(w >= 19)]
                    _, z, w = order(x, y, d, e)
                    chosen = amount(w, z)
                    best = (min if turn else max)(amount(*s) for s in dest(x, y, d, e))
                    self.assertEqual(best, chosen)
                    total += chosen
                self.assertEqual(36*val, total)
