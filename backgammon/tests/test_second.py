from pathlib import Path
import unittest

from check_second import PositionSet,inputs,prices
from second_query import Reader,one,Q

root=Path('certs')


class TestTwoAway(unittest.TestCase):
    def test_reply(self):
        r=Reader(root,32,'center',1,(9,10),(3,1))
        values={k:v for k,_,v in r.results(25,True)}
        self.assertEqual(values['pre-roll roll/pass'],values['roll'])
        self.assertLess(values['after take'],values['after pass'])
        self.assertLess(values['roll'],values['after pass'])

    def test_recurrence(self):
        # Reconstruct score 61 directly from the shifted post-Crawford
        # awards. The reader instead combines six scalar results.
        names=inputs(root/'second')
        first,P,_=prices(root,61)
        repl=PositionSet(root,names+[names[-1]],61,first,P)
        for tier,p in [('center',1),('two-T',0),('four-L',1)]:
            args=tier,p,(25,25),(1,2)
            direct=list(one(repl,*args))
            r=Reader(root,61,*args)
            for (k,u),(label,(a,b),v) in zip(direct,r.results(22,True),strict=True):
                self.assertEqual(k,label)
                self.assertEqual(u,v)
                self.assertLessEqual(a[0]*Q(10)**a[1],v)
                self.assertLessEqual(v,b[0]*Q(10)**b[1])

    def test_redouble(self):
        r=Reader(root,2,'two-T',0,(25,25),None)
        self.assertEqual([k for k,_,_ in r.results(20,False)],['pre-roll roll'])
        with self.assertRaisesRegex(ValueError,'four cube'):
            Reader(root,2,'four-L',1,(25,25),None)
