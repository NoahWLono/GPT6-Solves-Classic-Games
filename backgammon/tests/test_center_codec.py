from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import tempfile
import unittest

from center_codec import encode, decode


class CenterCodecTests(unittest.TestCase):
    def test_roundtrip(self):
        full = Path('certs/reduced-cash1.txt')
        packed = Path('certs/center1.txt')
        with tempfile.TemporaryDirectory() as base, redirect_stdout(StringIO()):
            tmp = Path(base)/'center'
            encode(full,tmp)
            self.assertEqual(tmp.read_bytes(),packed.read_bytes())
            decode(packed,tmp)
            self.assertEqual(tmp.read_bytes(),full.read_bytes())

    def test_malformed(self):
        rows = Path('certs/center1.txt').read_text().splitlines()
        with tempfile.TemporaryDirectory() as base, redirect_stdout(StringIO()):
            f = Path(base)/'bad'
            out = Path(base)/'decoded'
            for case in [rows[:-1],rows+rows[1:2],['DSZ1 1 64 0']+rows[1:]]:
                f.write_text('\n'.join(case)+'\n')
                with self.assertRaises(ValueError):
                    decode(f,out)
            for line in ('0 -1','0 0','1 2 3','9'*100):
                with self.subTest(line=line):
                    f.write_text('\n'.join([rows[0],line]+rows[2:])+'\n')
                    with self.assertRaises(ValueError):
                        decode(f,out)
