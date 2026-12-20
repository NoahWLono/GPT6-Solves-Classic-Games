"""Closed form, replay and corruption tests for the three-stage game."""
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import unittest

from check_toy import load
from toy import Plan, close, odds, solve


class Toy(unittest.TestCase):
    def test_odds(self):
        for r in (Q(1),Q(21,20),Q(1097,1000),Q(10977296,10000000)):
            p,w=odds(r)
            a=(13-10*r)/3
            b=(7-4*r)/6
            self.assertEqual(p-r*(1-p),-b)
            self.assertEqual(1-p-r*p,a/2)
            self.assertEqual(3*w-(1-w)*b,a/2)
            self.assertGreaterEqual(-3*r*w+(1-w)*a,-b/2)
        for r in (Q(9,10),Q(109773,100000),Q(4)):
            with self.assertRaises(ValueError):odds(r)

    def test_clipped(self):
        for lo,hi in product((None,Q(1,9),Q(2,3)),repeat=2):
            a=Plan(0,Q(2,5),Q(1,7),Q(6,7),(lo,hi,lo))
            b=Plan(1,Q(4,9),Q(1,17),Q(6,7),(hi,lo,hi))
            x,y=close(a,b),close(b,a)
            self.assertEqual(x,a.at(y)[2])
            self.assertEqual(y,b.at(x)[2])

    def test_replay(self):
        table=load(Path('certs/toy12.xz'))
        self.assertEqual(table.verify()[0],22860)
        fresh={}
        for a,b,spent in product(range(1,6),range(1,6),(False,True)):
            scores=solve(a,b,spent,*odds(table.r),fresh)
            self.assertEqual(fresh[a,b,spent],table.opening(a,b,spent))
            for (s,i,c),price in scores.items():
                self.assertEqual(tuple(price),table.rows[a,b,spent,s,i,c])
        key=(1,1,0,1,0,0)
        _,t,d=table.rows[key]
        table.rows[key]=(Q(1),t,d)
        with self.assertRaisesRegex(ValueError,'Bellman'):
            table.verify()
