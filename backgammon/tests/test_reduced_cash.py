from contextlib import redirect_stdout
from fractions import Fraction as Q
from io import StringIO
from pathlib import Path
import tempfile
import unittest

from check_reduced_cash import Audit


class ReducedCashTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.fixture = Path('certs/reduced-cash1.txt')
        cls.root = ((0,5),(0,1))
        cls.a = Audit(cls.fixture)
        with redirect_stdout(StringIO()):
            cls.gaps = cls.a.verify()
            cls.reachable = cls.a.reachable(cls.gaps)

    def test_count_and_prices(self):
        self.assertEqual(len(self.gaps),77)
        self.assertEqual(len(self.reachable),428)
        self.assertEqual(sum((s,r) in self.reachable for g,s,r in self.gaps),12)
        self.assertEqual(len(self.reachable[self.root,1]),6)
        lo,hi = self.a.prices[self.root]
        self.assertEqual(tuple(Q(x,self.a.d) for x in (*lo,*hi)),(
            Q(1,28),Q(1,7),Q(1,14),Q(1,14),Q(1,7),Q(2,7),Q(2,7),Q(2,7)))

    def test_monitor(self):
        report = self.a.policy(self.root,1)
        self.assertEqual(report['roller']['lower'],[Q(1,7),Q(1,14)])
        self.assertEqual(report['roller']['upper'],[Q(25,112),Q(2,7)])
        self.assertEqual(report['roller']['pick'],0)
        self.assertEqual(report['responder']['pick'],1)
        self.assertEqual(report['responder']['switch_if_monitoring'],[0])
        self.assertEqual(report['roller']['switch_if_monitoring'],[0])
        checker = self.a.policy(self.root,0,(1,2))['checker']
        self.assertEqual(checker['actions'][checker['pick']],((5,4,1),(4,2,2)))
        self.assertEqual(checker['lower'],[Q(-2,7),-1])
        self.assertEqual(self.a.policy(self.root,0),{'forced':'roll'})
        self.assertEqual(self.a.policy(self.root,1,reserve=0)['responder']['pick'],0)
        with self.assertRaisesRegex(ValueError,'bad reserve'):
            self.a.policy(self.root,1,reserve=66)

    def test_bad_certificate(self):
        original = self.fixture.read_text().splitlines()
        with tempfile.TemporaryDirectory() as directory:
            f = Path(directory)/'bad.txt'
            for line,column,expect in ((1,5,'Bellman'),(0,2,'guard|price bounds|fee'),
                                       (1,4,'bad row')):
                with self.subTest(line=line,column=column):
                    changed = original.copy()
                    row = changed[line].split()
                    row[column] = '0'
                    changed[line] = ' '.join(row)
                    f.write_text('\n'.join(changed)+'\n')
                    with self.assertRaisesRegex(ValueError,expect):
                        Audit(f).verify()
            f.write_text('\n'.join(original[:-1]))
            with self.assertRaisesRegex(ValueError,'incomplete domain'):
                Audit(f)
