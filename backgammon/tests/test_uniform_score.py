import unittest
from fractions import Fraction

from uniform_score import HEIGHT, PLACEMENTS, comparison, cutoff, loss, minimum, reserve, upper


class UniformScore(unittest.TestCase):
    def test_reserve(self):
        for q in range(0, 80, 5):
            d = Fraction(1, 2**q)
            t = 3*2**(1+q+2)/(d/2)
            self.assertEqual(reserve(q), 6+t*(1+24*(q+1)+(q+1)**2))
            self.assertEqual(2*d*2**(65+q), HEIGHT)
        self.assertLess(4 + 15*(PLACEMENTS+1), 4*HEIGHT)

    def test_minimum(self):
        for n in [0, 1, 10**23, 10**26, 10**32, 10**64, 10**100, 10**200]:
            q, value = minimum(n)
            self.assertEqual(value, min(loss(n, i) for i in range(n.bit_length()+1)))
            self.assertEqual(value, loss(n, q))
            self.assertLessEqual(value/n if n else 0, Fraction(upper(value/n)) if n else 0)

    def test_mesh(self):
        self.assertEqual(cutoff(1), 67)
        self.assertEqual(comparison(3, 1), 3)
        self.assertEqual(comparison(3, 11), Fraction(3, 1024))
        self.assertEqual(upper(Fraction(1,3), 2), "0.34")
        self.assertEqual(upper(Fraction(1,4), 2), "0.25")
        for bad in [lambda: minimum(-1), lambda: cutoff(0), lambda: comparison(5,0)]:
            with self.assertRaises(ValueError):
                bad()
