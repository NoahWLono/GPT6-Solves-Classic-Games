"""Phase consistency, match resets and forced terminal play."""
from dataclasses import replace
from fractions import Fraction
import unittest

from rules import START,DICE,Game,plays,consistent,side


class PhaseTests(unittest.TestCase):
    def test_static_invariants(self):
        for x in ((),(START[0],),([0]*26,)*2,
                  (side(25,*range(1,7),*range(1,7)),)*2,(side(),side()),
                  (side(1),side(24)),(side(1,n=4),side(1,n=4))):
            self.assertFalse(consistent(x))
            with self.assertRaises(ValueError):Game(board=x,phase='pre')
        for board in ((side(),side(1)),(side(1),side())):
            self.assertTrue(consistent(board))
            with self.assertRaises(ValueError):Game(board=board,phase='pre')
            with self.assertRaises(ValueError):plays(board,(2,1))
        with self.assertRaises(ValueError):plays((side(1),side(24)),(1,2))
        with self.assertRaises(ValueError):plays(START,(1.0,1))
        with self.assertRaises(ValueError):side(True)

    def test_impossible_phases(self):
        for args in [
          dict(board=(side(1),side(1))),dict(cube=2,owner=1),
          dict(phase='response',cube=2,owner=1),dict(phase='response',cap=1),
          dict(phase='response',away=(1,2)),dict(phase='response',away=(1,2),crawford_used=True),
          dict(phase='response',away=(2,4),cube=2,owner=0),
          dict(phase='roll',away=(2,1),cube=2,owner=1),
          dict(phase='pre',away=(2,1),cube=4,owner=1,crawford_used=True),
          dict(phase='pre',away=(3,2),crawford_used=True),
          dict(phase='pre',away=(3,2),jacoby=True),
          dict(phase='move'),dict(phase='move',dice=(1,7)),dict(phase='roll',dice=(5,6)),
          dict(phase='over',reward=-1),dict(phase='over',reward=1,away=(2,3)),
          dict(phase='over',reward=1,board=(side(),side(*[20]*15))),
          dict(away=(1,)),dict(away=(2,3,4)),dict(away=(0,3)),dict(crawford_used=True),
          dict(phase='pre',turn=True),dict(phase='pre',cube=3,owner=1),
          dict(phase='roll',cube=4,owner=1,cap=2),dict(phase='roll',cap=5)]:
            with self.subTest(args=args),self.assertRaises(ValueError):Game(**args)

    def test_opening_moves_and_exchange(self):
        for p,g in Game(away=(7,7)).chance():
            self.assertEqual(p,Fraction(1,30))
            actor,moves=g.decisions()
            self.assertEqual(actor,g.turn)
            swapped=replace(g,turn=1-actor,dice=g.dice[::-1])
            reverse=swapped.decisions()[1]
            self.assertEqual(set(moves),set(reverse))
            for action,s in moves.items():
                self.assertEqual(s,replace(reverse[action],board=reverse[action].board[::-1],turn=s.turn))
                self.assertEqual((s.phase,s.turn),('pre',1-actor))
                self.assertTrue(s.can_double)
                self.assertTrue(consistent(s.board))

    def test_standard_dance_double(self):
        a=side(25)
        b=side(*range(1,7),*range(1,7))
        g=Game(board=(a,b),phase='pre')
        offer=g.decisions()[1]['double']
        self.assertEqual(offer.decisions()[1]['pass'].reward,1)
        accepted=offer.decisions()[1]['take']
        for p,after in accepted.chance():
            self.assertEqual(p,Fraction(1,36))
            nexts=after.decisions()[1]
            self.assertEqual(list(nexts),[()])
            self.assertEqual(nexts[()].board,g.board)
            self.assertTrue(nexts[()].can_double)
            redouble=nexts[()].decisions()[1]['double']
            self.assertEqual(redouble.decisions()[1]['pass'].reward,-2)

    def test_crawford_transition(self):
        g=Game(phase='move',turn=1,board=(side(5),side(1)),dice=(1,6),away=(1,3))
        self.assertTrue(g.crawford)
        fresh=next(iter(g.decisions()[1].values()))
        self.assertEqual(fresh,Game(away=(1,2),crawford_used=True))
        trailer=replace(fresh,turn=1,phase='pre')
        answers=trailer.decisions()[1]['double'].decisions()[1]
        self.assertEqual(answers['pass'],Game(away=(1,1),crawford_used=True))
        self.assertEqual((answers['take'].cube,answers['take'].owner),(2,0))
        self.assertFalse(replace(answers['take'],phase='pre',turn=0).can_double)
        winning=replace(answers['take'],phase='move',board=g.board,dice=g.dice)
        terminal=next(iter(winning.decisions()[1].values()))
        self.assertEqual((terminal.reward,terminal.board[1]),(-1,side()))

    def test_margins_post_double_jacoby(self):
        for loser,margin in [(side(22),1),(side(*[6]*15),2),(side(*[25]*15),3)]:
            for t in (0,1):
                b=(side(1),loser)
                g=Game(phase='move',board=b if t==0 else b[::-1],turn=t,dice=(3,3),
                       cube=4,owner=1-t,jacoby=True)
                done=next(iter(g.decisions()[1].values()))
                self.assertEqual(done.reward,(1-2*t)*4*margin)
                with self.assertRaises(ValueError):done.decisions()
                with self.assertRaises(ValueError):done.chance()


if __name__=='__main__':unittest.main()
