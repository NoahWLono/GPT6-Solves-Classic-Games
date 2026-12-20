import unittest
from rules import Game, side, plays, START, DICE, consistent, multiplier, singles
from money import witness, dance
from fractions import Fraction as F


class Rules(unittest.TestCase):
    def test_open(self):
        self.assertTrue(consistent(START))
        self.assertEqual(sum(i*n for i,n in enumerate(START[0])), 167)
        opening = Game().chance()
        self.assertEqual(len(opening), 30)
        self.assertEqual(sum(p for p,g in opening if g.turn == 1), F(1,2))
        for p,g in opening:
            self.assertEqual(p, F(1,30))
            self.assertEqual(g.turn, int(g.dice[0] < g.dice[1]))
            self.assertFalse(g.can_double)
        self.assertEqual(sum(p for p,g in Game(phase="roll").chance()), 1)

    def test_bar(self):
        a,b = side(25,25,8),side(3,3,4)
        for seq,(x,y) in plays((a,b),(3,4)):
            self.assertEqual(seq, ((4,25),))
            self.assertEqual((x,y),(side(25,21,8),side(3,3,25)))
            self.assertTrue(consistent((x,y)))
        self.assertEqual(plays((a,b),(3,3)), [((),(a,b))])

    def test_order(self):
        self.assertEqual(plays((side(1),side(6)),(4,5))[0].steps, ((5,1),))
        # A high die first would bear off immediately. Moving 1 first uses both.
        self.assertEqual([x.steps for x in plays((side(3),side(6)),(4,1))],
                         [((1,3),(4,2))])
        self.assertTrue(all(len(p.steps)==4 for p in plays(START,(1,1))))
        self.assertEqual(len(plays((side(2,2,2),side(6)),(2,2))[0].steps),3)
        self.assertEqual([s.source for s,r in singles((side(2,5),side(6)),6)], [5])
        self.assertEqual([s.source for s,r in singles((side(2,7),side(6)),2)], [7])

    def test_cube(self):
        pre = Game(phase="pre",away=(2,3))
        resp = pre.decisions()[1]["double"]
        self.assertEqual(resp.decisions()[0],1)
        take = resp.decisions()[1]["take"]
        self.assertEqual((take.owner,take.cube,take.phase,take.turn),(1,2,"roll",0))
        craw = resp.decisions()[1]["pass"]
        self.assertEqual(craw.away,(1,3))
        self.assertTrue(craw.crawford)
        from dataclasses import replace
        self.assertFalse(replace(craw,phase="pre",turn=1).can_double)
        post = replace(craw,turn=1)._win(1)
        self.assertTrue(post.crawford_used)
        self.assertFalse(replace(post,phase="pre").can_double)
        self.assertTrue(replace(post,phase="pre",turn=1).can_double)
        redouble = replace(take,phase="pre",turn=1).decisions()[1]["double"]
        self.assertEqual(redouble.decisions()[1]["take"].cube,4)
        self.assertEqual(redouble.decisions()[1]["pass"].away,(2,1))
        self.assertFalse(Game(phase="pre",cap=1).can_double)
        self.assertFalse(Game(phase="pre",cube=2,owner=1).can_double)

    def test_score(self):
        self.assertEqual([multiplier(x) for x in [side(25),side(*[6]*15),
                                                    side(*[25]*15),side(*[19]*15)]],[1,2,3,3])
        for jacoby in [False,True]:
            g = Game(board=(side(1),side(*[19]*15)),phase="move",dice=(2,3),jacoby=jacoby)
            self.assertEqual(next(iter(g.decisions()[1].values())).reward,1 if jacoby else 3)

    def test_unbounded(self):
        b = witness()
        self.assertEqual((dance(b),dance(b[::-1])),(F(25,36),F(4,9)))
        self.assertEqual(4*dance(b)*dance(b[::-1]), F(100,81))
        self.assertFalse(consistent((side(25,*range(1,7),*range(1,7)),)*2))

    def test_symmetry(self):
        for d,e in DICE:
            a = plays(START,(d,e))
            self.assertEqual(set(a),set(plays(START,(e,d))))
            self.assertTrue(all(consistent(p.result) for p in a))
