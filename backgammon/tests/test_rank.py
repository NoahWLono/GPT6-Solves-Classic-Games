from unittest import TestCase
from rules import START,side
from static_rank import rank,unrank,count


class IndexTests(TestCase):
    def test_limit(self):
        self.assertEqual(count(),18528583971150433019)
        for i in [0,2**64-1,2**64,count()-1]:
            self.assertEqual(rank(unrank(i)),i)
        self.assertEqual(unrank(rank(START)),START)

    def test_bad(self):
        for i in [-1,True,count()]:
            with self.assertRaises(ValueError):unrank(i)
        for n in [0,16,True]:
            with self.assertRaises(ValueError):count(n)
        lock=side(*[p for p in range(1,7) for _ in range(2)],25)
        for b in [(side(),side(1)),(side(1),side(24)),(lock,lock)]:
            with self.assertRaises(ValueError):rank(b)

    def test_last_turn(self):
        self.assertEqual(count(after=True),18334992034513260059)
        self.assertEqual(unrank(rank(START,after=True),after=True),START)
        for i in [0,2**63,count(after=True)-1]:
            self.assertEqual(rank(unrank(i,after=True),after=True),i)
        with self.assertRaises(ValueError):rank((side(25),side(25)),after=True)
        for b in [(side(1,1),side(25)),(side(25),side(21,25))]:
            self.assertEqual(unrank(rank(b,after=True),after=True),b)
