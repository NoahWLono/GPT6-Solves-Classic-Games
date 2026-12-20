"""Regression checks independent of generating the policy files."""
import json
import lzma
from pathlib import Path
import unittest

from check_post_family import Grid,plan,Q
from post_query import Query,DecimalBound

root=Path('certs')
folder=root/'postfamily'


def rational(pair):
    m,e=pair
    return m*Q(10)**e


class TestPost(unittest.TestCase):
    def test_crossing(self):
        for score,want in [(32,'roll/pass'),(33,'double/pass')]:
            q=Query(root,score)
            row=dict(q.lookup((9,10)))
            v={k:q.exact(w) for k,w in row.items()}
            self.assertGreater(v['after take'],v['after pass'])
            self.assertNotEqual(v['roll'],v['after pass'])
            self.assertEqual(v['pre-roll '+want],max(v['roll'],v['after pass']))
            for w in row.values():
                a,b=q.bounds(w,30)
                self.assertLessEqual(rational(a),q.exact(w))
                self.assertLessEqual(q.exact(w),rational(b))

    def test_overlap(self):
        data=json.loads(lzma.decompress((root/'post1.index.xz').read_bytes()))
        for n in (1,2,7,32,33,34,37,41):
            q=Query(root,n)
            w=next(q.lookup())[1]
            a,b=data['prefix'][n-1]
            self.assertEqual(q.exact(w),Q(int(a,16),int(b,16)))
        for n in (42,51,64):
            q=Query(root,n)
            w=next(q.lookup())[1]
            a,b=q.bounds(w,40)
            v=q.exact(w)
            self.assertLessEqual(rational(a),v)
            self.assertLessEqual(v,rational(b))

    def test_corruption(self):
        cfg=plan(folder)
        grid=Grid(folder/cfg['tail'],window=cfg['window'])
        s=(2,2)
        grid.db[2,0,s]=(0,)*5
        with self.assertRaisesRegex(ValueError,'Bellman'):
            grid.decision(2,0,s)
        g=Grid(folder/cfg['tail'],window=(1,2,1))
        with self.assertRaisesRegex(ValueError,'bracket'):
            g.verify()

    def test_extreme(self):
        q=Query(root,10**22)
        w=next(q.lookup())[1]
        a,b=q.bounds(w,24)
        self.assertEqual(a[1],b[1])
        self.assertEqual(a[1],-798389505368691945280)
        self.assertEqual(b[0]-a[0],1)
        for upper in (True,False):
            calc=DecimalBound(5,upper)
            pairs=[(1,0),(1,-10**22)]
            self.assertEqual(rational(calc.inner(pairs,pairs)),1+Q(int(upper),10000))

    def test_dmp(self):
        for c in (0,1):
            q=Query(root,1,c)
            self.assertEqual(q.exact(next(q.lookup())[1]),Q(1,2))
            self.assertEqual(next(q.lookup((25,25)))[0],'pre-roll roll')
