"""Exact cubeless one-active-checker prices on the closed optimality cone."""
import argparse
from fractions import Fraction as Q
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / 'certs'


def domain(x, y):
    return 0 < x <= 25 and 0 < y <= 25 and x + y != 25


def load(name):
    rows = json.loads((ROOT / (name+'.json')).read_text())
    table = {(x, y): Q(v) for x, y, v in rows}
    if len(table) != len(rows) or len(table) != 601 or not all(
            domain(x, y) for x, y in table):
        raise ValueError('incomplete one-checker table')
    return table


def order(x, y, d, e):
    """Trace of die and source pairs, followed by mover and opponent distances."""
    if not domain(x, y) or not 1 <= d <= 6 or not 1 <= e <= 6:
        raise ValueError('invalid live board or die')
    if x <= d:
        first = x <= e <= d
    elif x <= e:
        first = True
    else:
        first = (x+y == 25+d) == (x-d-e > 6)
    if not first:
        d, e = e, d
    path = []
    for i in ((d,)*4 if d == e else (d, e)):
        path.append((i, x))
        x = max(0, x-i)
        if x == 0:
            break
        if x+y == 25:
            y = 25
    return tuple(path), x, y


def boundary(single, ordinary, z, y):
    def delta(t):
        return t[25, z] - t[y, z]
    s, o = delta(single), delta(ordinary)
    return (o - 3*s) / (o - 2*s)


class Chart:
    def __init__(self):
        self.single, self.ordinary = load('lone-last'), load('one')
        self.lower, self.upper = (boundary(self.single, self.ordinary, z, y)
                                  for z, y in ((7, 17), (6, 13)))

    def check(self, p, q):
        if not self.lower*p <= q <= self.upper*p:
            raise ValueError('prizes outside the proved interval for this policy')

    def value(self, x, y, p=1, q=1):
        p, q = Q(p), Q(q)
        self.check(p, q)
        if not domain(x, y):
            raise ValueError('invalid live board')
        return (3*p - 2*q)*self.single[x, y] + (q-p)*self.ordinary[x, y]

    def post(self, x, y, d, e, p=1, q=1):
        p, q = Q(p), Q(q)
        self.check(p, q)
        path, z, w = order(x, y, d, e)
        v = -self.value(w, z, p, q) if z else q if w >= 19 else p
        return path, z, w, v


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('board', type=int, nargs='*', metavar='DISTANCE')
    parser.add_argument('--dice', type=int, nargs=2)
    parser.add_argument('--prizes', type=Q, nargs=2, default=(1, 1),
                        help='wins with loser at distances 1–18 and 19–25')
    args = parser.parse_args()
    chart = Chart()
    if not args.board and not args.dice:
        print('lower', chart.lower, '\nupper', chart.upper)
        return
    if len(args.board) != 2:
        parser.error('supply two distances, roller first')
    try:
        value = chart.value(*args.board, *args.prizes)
        print('pre-roll', value)
        if args.dice:
            path, z, w, post = chart.post(*args.board, *args.dice, *args.prizes)
            print('die and source', path, 'final distances', (z, w))
            print('post-roll', post)
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == '__main__':
    main()
