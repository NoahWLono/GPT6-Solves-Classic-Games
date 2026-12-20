import json
import lzma
from fractions import Fraction as Q
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from check_lone_heat import Replay, column
from lone_heat_query import ROOT, query
from lone_schedule import Schedule, order


class TestHeat(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.cube = Replay(ROOT/'original-1.xz', 1, False)
        cls.cube.verify()

    def test_exchange_and_tie(self):
        h = self.cube
        u = Q(1, 1 << h.bits)
        self.assertGreater(h.sigma, 3)
        play = lambda p, z: query(h, (6, 1), p, 1, 'center', z, (3, 1))
        self.assertEqual(play(0, 0)['pre_roll'], 1)
        self.assertEqual(play(0, u)['offer'], 'double')
        self.assertEqual(play(0, -u)['offer'], 'roll')
        self.assertEqual(play(1, -u), play(0, u))
        self.assertEqual(play(0, u)['pre_roll'], 1+u*(1-h.sigma))
        self.assertEqual(play(0, -u)['pre_roll'], 1-u*(4-2*h.sigma))
        self.assertEqual(play(0, u)['endpoint'], (2, 1))
        self.assertRaises(ValueError, play, 0, 2*u)

    def test_reject(self):
        h = self.cube
        for pos, stake, owner in [((25, 0), 1, 'center'), ((20, 5), 2, 'roller'),
                                  ((1, 1), 2, 'center'), ((1, 1), 4, 'roller')]:
            with self.assertRaises(ValueError):
                query(h, pos, 1, stake, owner, 0)

    def test_cubeless_moments(self):
        model = Schedule()
        h = Replay(ROOT/'original-0.xz', 0, False)
        h.verify()
        high = Q(0)
        for d in range(1, 7):
            for e in range(d+1, 7):
                _, x, y = order(24, 24, d, e)
                high += model.high[y, x]/15
        self.assertEqual(h.first, 2+high)
        self.assertEqual(h.second, 4+5*high)
        self.assertEqual(h.sigma, (4+5*high)/(2+high))

    def test_not_monotone(self):
        def ratio(k):
            with lzma.open(ROOT/f'last-{k}.xz', 'rt') as f:
                return column(json.load(f)['summary'], 3)[0]
        self.assertTrue(ratio(4) > ratio(5) < ratio(6))

    def test_damage(self):
        with lzma.open(ROOT/'last-0.xz', 'rt') as f:
            data = json.load(f)
        with TemporaryDirectory() as tmp:
            path = Path(tmp)/'bad.xz'
            def reject():
                with lzma.open(path, 'wt') as f:
                    json.dump(data, f)
                with self.assertRaises(ValueError):
                    Replay(path, 0, True).verify()
            v = data['cuts'][0][-1]
            v[1] = hex(int(v[1], 16)+1)
            reject()
            data['cuts'].pop()
            reject()


if __name__ == '__main__':
    unittest.main()
