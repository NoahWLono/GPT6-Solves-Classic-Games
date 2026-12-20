"""Independent cross-checks of the three-away reader and renewal verifier."""
from pathlib import Path
from fractions import Fraction as Q
import unittest
import tempfile

from award_rows import Chart,INDEX,NUM
from check_mini import Replay
from check_three import read_plan,make,traces,contexts
from third_query import Index,policy,DecimalBound
from post_query import Query


def rational(x):
    m,e=x
    return m*Q(10)**e


class Third(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.root=Path('certs')
        cls.data=Index(cls.root)
        cls.ref=Replay(cls.root/'match5.xz',0,5,False)

    def test_small(self):
        for n in (2,3,4,5):
            first=self.data.bounds(n,{'opening':None},30)['opening']
            x=(self.ref.fresh(n,3,0)+1)/2
            self.assertLessEqual(rational(first[0]),x)
            self.assertLessEqual(x,rational(first[1]))
        for k,p,s,d in [(0,1,(25,25),(2,3)),(2,0,(9,4),(1,6)),(5,0,(6,23),(3,3))]:
            n=5
            act,rows=policy(self.data,n,k,p,s,d)
            tier=[(1,0),None,(2,1),None,None,(8,-1)][k]
            key=((3,n,0) if p else (n,3,0))+tier
            sign=1-2*p
            v=self.ref.table[key][s]
            a=max(self.ref.choices(key,s,d).values())
            bounds=self.data.bounds(n,rows,25)
            for label,x in [('before roll',v),('conditional roll',a)]:
                lo,hi=map(rational,bounds[label])
                self.assertTrue(lo<=(1+sign*x)/2<=hi)

    def test_tail(self):
        # Recompute through the join in the normalized units. The same
        # unnormalized post-Crawford value has a separate reader.
        end=self.data.last
        for n in (end,end+1,end+30,end+30000,10**16):
            row=self.data.window(n,DecimalBound(30,False))
            top=self.data.window(n,DecimalBound(30,True))
            for j,kind in [(-1,1),(-2,0)]:
                q=Query(self.root,n,kind)
                b0,b1=q.bounds(next(q.lookup())[1],20)
                def le(a,b):
                    m,e=a
                    t,u=b
                    gap=e-u
                    self.assertLess(abs(gap),100)
                    return m*10**max(0,gap)<=t*10**max(0,-gap)
                self.assertTrue(le(row[j],b1) and le(b0,top[j]),(n,j))
            self.assertTrue(le(row[0],top[0]) and le(row[-1],top[0]))
            if n>end:
                # Check a board-opening recomputation as an independent
                # expression for the new scalar.
                c=[None]*6
                make(c,traces(self.data.plan,n),n)
                a,b=c[0].opening()
                o=self.data.bounds(n,{'via rows':(c[0].labels,a,b),'scalar':None},17)
                x,y=o.values()
                self.assertTrue(le(x[0],y[1]) and le(y[0],x[1]))

    def test_context(self):
        self.assertEqual(len(contexts(2)),4)
        self.assertEqual(len(contexts(3)),5)
        self.assertEqual(len(contexts(5)),6)
        with self.assertRaises(ValueError):
            policy(self.data,3,5,1,(4,22))
        with self.assertRaises(ValueError):
            policy(self.data,1000,0,1,(4,21))

    def test_corruption(self):
        row=[0]*NUM
        row[INDEX[0,(1,1)]]=1
        with self.assertRaisesRegex(ValueError,'illegal choice'):
            Chart(8,3,row,(None,None))
        with tempfile.TemporaryDirectory() as d:
            path=Path(d)/'bad'
            path.write_text('three-v1 100\n2 0 0\n3 5\n5 9\nend\n')
            with self.assertRaisesRegex(ValueError,'noncanonical'):
                read_plan(path)


if __name__=='__main__':
    unittest.main()
