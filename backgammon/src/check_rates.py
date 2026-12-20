"""Check a finite plan for the exponential match comparison, using fractions."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path

INPUT = Path(__file__).resolve().parents[1]/'certs'/'rates.txt'


def require(cond, message):
    if not cond:
        raise ValueError(message)


def verify(A, B, w, plan):
    """Price all awards after an offeree's two possible responses."""
    require(min(A, B, w)>0 and len(plan)>=2, 'nonpositive scale or too short')
    a, l = Q(A+1, A), Q(B, B+1)
    require(a**6 <= 2, 'Crawford')
    x, y, z = w, w, 2*w
    for i, (t, next_z) in enumerate(plan):
        s = 2**i
        require(0 <= t <= y and next_z >= 0, 'invalid share')
        require(next_z+(y-t)*a**s <= z, 'pass')
        for j in (s, s+s, 3*s):
            require(max(x*a**j+y*l**j, x*l**j+y*a**j) <= z, 'paired awards')
            if i+1 == len(plan):
                require(max(x*a**j+t*l**(2*j), x*l**j+t*a**(2*j)) <= next_z,
                        'unmatched final double')
            elif s > 1:
                require(x*a**j <= z and y*a**(2*j) <= z, 'sufficient stake')
        x, y, z = t, x, next_z


def read(filename=INPUT):
    rows = {}
    for no, line in enumerate(Path(filename).read_text(encoding='ascii').splitlines(), 1):
        fields = line.split()
        require(len(fields) >= 7 and len(fields)%2 == 1, f'bad row {no}')
        require(all(s.isdecimal() for s in fields), 'unsigned integers required')
        A, B, w, *rest = map(int, fields)
        plan = list(zip(rest[::2], rest[1::2]))
        verify(A, B, w, plan)
        require((A, B) not in rows, 'duplicate row')
        rows[A, B] = w, plan
    require(rows, 'empty file')
    return rows


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('filename', type=Path, nargs='?', default=INPUT)
    rows = read(ap.parse_args().filename)
    print('verified', len(rows), 'plans,', sum(len(p) for _, p in rows.values()),
          'stake levels, largest final stake', 2**(max(len(p) for _, p in rows.values())-1))


if __name__ == '__main__':
    main()
