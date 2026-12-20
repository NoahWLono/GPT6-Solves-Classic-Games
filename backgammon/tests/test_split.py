"""Independent checks on mixture records and outward-rounded display."""
from fractions import Fraction as Q
import unittest

from check_split import read, verify
from rate_query import best


class Split(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.records=read()

    def test_count(self):
        self.assertEqual(len(self.records),87)
        self.assertEqual(sum(len(t) for w,t in self.records.values()),1494)
        self.assertEqual(max(len(t) for w,t in self.records.values()),184)

    def test_small_fractional_powers(self):
        done=0
        for (A,B),(W,rows) in self.records.items():
            if len(rows)>9:continue
            done+=1
            x,y,z=W,W,2*W
            for i,(a,b,u,v) in enumerate(rows):
                g=Q(A+1,A)**(1<<i)
                l=Q(B,B+1)**(1<<i)
                for f in range(1,4):
                    G,L=g**f,l**f
                    self.assertLessEqual(max(x*G+y*L,x*L+y*G),z)
                    if not i:
                        self.assertLessEqual(v+(y-a)*g,z)
                    elif i+1==len(rows):
                        self.assertLessEqual(u+(y-a)*g,z)
                        self.assertLessEqual(max(x*G+a*L**2,x*L+a*G**2),u)
                    else:
                        self.assertLessEqual(max(x*G,y*G**2),z)
                        self.assertLessEqual(u+v,z)
                        self.assertLessEqual(max((x-b)*G+(y-a)*L**2,(x-b)*L+(y-a)*G**2),u)
                x,y,z=a,b,v
        self.assertGreater(done,40)

    def test_rejections(self):
        for (A,B),(W,rows) in self.records.items():
            a,b,u,v=rows[0]
            for wrong in (rows[:1], [(a,b,u,3*W)]+rows[1:],
                          rows[:-1]+[(0,0,0,0)], [(a,b+1,u,v)]+rows[1:]):
                with self.assertRaises(ValueError):
                    verify(A,B,W,wrong)
        W,rows=self.records[96,70]
        self.assertGreater(len(rows),2)
        a,b,u,v=rows[1]
        with self.assertRaisesRegex(ValueError, 'split'):
            verify(96,70,W,rows[:1]+[(a,b,0,v)]+rows[2:])
        with self.assertRaises(ValueError):
            verify(1,70,W,rows)

    def test_combined_query(self):
        for n,m,choice in [(1000,500,(31,18)), (13000,10000,(390,316)),
                           (14000,10000,(220,172)),(15000,10000,(96,70))]:
            (v,e),(A,B)=best(n,m)
            self.assertEqual((A,B),choice)
            self.assertLessEqual(Q(A,A+1)**n*Q(B+1,B)**(m-1),v*Q(10)**e)
        (v,e),_=best(1098*10**60,10**63)
        self.assertLess(v*Q(10)**e, Q(1,10000))


if __name__=='__main__':
    unittest.main()
