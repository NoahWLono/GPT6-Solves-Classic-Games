"""Exercise both certificate paths independently of the Lean translation."""
from fractions import Fraction as Q
from io import StringIO
from math import comb
from pathlib import Path
import unittest
from check_envelope import verify
from envelope import interval, stream, write_book

SAMPLE = Path(__file__).resolve().parents[1]/'certs'/'envelope25.txt'


def encode(rows, bits):
    f = StringIO()
    write_book(rows, len(rows)-1, bits, f)
    return f.getvalue()


class Envelopes(unittest.TestCase):
    def test_reproduce(self):
        rows = list(stream(25, 25))
        self.assertEqual(encode(rows, 96), SAMPLE.read_text(encoding='ascii'))
        with open(SAMPLE, encoding='ascii') as f:
            self.assertEqual(verify(f), (96, rows))
        self.assertEqual(interval(17, 2), (Q(9, 131072),
                         Q(5752355658645941145236661183, 39614081257132168796771975168)))

    def test_scores(self):
        for bits in (1, 2, 8, 43, 96, 265):
            s = 1 << bits
            rows = list(stream(30, 30, bits))
            self.assertEqual(verify(StringIO(encode(rows, bits))), (bits, rows))
            for n, row in enumerate(rows[1:], 1):
                for m, c in enumerate(row[1:], 1):
                    self.assertLessEqual(c.v+rows[m][n].v, s)
                    if n == m:
                        self.assertEqual(2*c.v, s)
                    if n > m and bits >= n+m:
                        # Compare (independently) with the half-fair theorem.
                        num = sum(comb(n+m-1, i) for i in range(m))
                        self.assertGreaterEqual(c.v, num << (bits-n-m))
                    if c.b:
                        # Recheck both continuation prices on *all* multipliers.
                        q = Q(c.a, c.b)
                        d = row[m-1].v
                        for sign, price in ((1, c.x), (-1, c.y)):
                            def future(j):
                                return rows[max(n-j, 0)][m].v if sign > 0 else row[max(m-j, 0)].v
                            for f in (1, 2, 3):
                                self.assertLessEqual(price, future(f))
                                self.assertLessEqual(price, (1-q)*d+q*future(2*f))
        for n, m in ((1, 1), (9, 7), (4, 25), (31, 24)):
            lo, hi = interval(n, m)
            self.assertEqual(interval(m, n), (1-hi, 1-lo))

    def test_corrupt(self):
        rows = list(stream(25, 25, 96))
        def damage(i, j, **kwargs):
            original = rows[i][j]
            rows[i][j] = original._replace(**kwargs)
            with self.assertRaisesRegex(ValueError, 'rejected'):
                verify(StringIO(encode(rows, 96)))
            rows[i][j] = original
        damage(0, 2, v=(1 << 96)+1)
        damage(1, 7, v=(1 << 96))
        damage(9, 1, v=rows[9][1].v+1)
        damage(17, 2, a=1)
        damage(17, 2, v=rows[17][2].v+1)
        i, j = next((i, j) for i, row in enumerate(rows) for j, c in enumerate(row)
                    if 0 < c.a < c.b)
        damage(i, j, a=rows[i][j].b+1)
        damage(i, j, x=1 << 97)
        damage(i, j, v=rows[i][j].v+1)
        data = encode(rows, 96)
        for tamper in (data+'0\n', data.rsplit('\n', 2)[0],
                       data.replace('v1', 'v2'), data.replace('\n0 ', '\n-1 ', 1)):
            with self.assertRaises(ValueError):
                verify(StringIO(tamper))

    def test_domain(self):
        for args in ((0, 4), (3, -5), (3, 1, 0)):
            with self.assertRaises(ValueError):
                interval(*args)


class Joint(unittest.TestCase):
    def test_dyadic(self):
        from match_bounds import combined, joint_dyadic
        for n in range(1, 25):
            for m in range(1, 25):
                a, b = joint_dyadic(n, m)
                self.assertEqual((1-b, 1-a), joint_dyadic(m, n))
                g = Q(sum(comb(n+m-1, i) for i in range(m)), 2**(n+m-1))
                self.assertTrue(g/2 <= a <= b <= (1+g)/2)
                for digits in (2, 17):
                    l, r = (x*Q(10)**y for x, y in combined(n, m, digits))
                    self.assertTrue(0 <= l <= a <= b <= r <= 1)
        self.assertEqual(joint_dyadic(4, 1), (Q(1, 16), Q(1, 4)))
        r = combined(10**19, 10**17, 20)
        self.assertLess(r[0][1], -(10**18))
