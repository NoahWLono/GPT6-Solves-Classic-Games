"""Independent verification of a neutral line for a one-checker opening.

No solver, matrix inversion or tolerance. Take the bar values as boundary
data, solve the remaining acyclic problem using ordered dice and require
exact equality on every return to the bar. Compare two affine functions at
zero and on a common positive interval, shrinking the radius as needed.
"""
import argparse
from collections import Counter
from fractions import Fraction as Q
import json
import lzma
from math import lcm
from pathlib import Path
from time import monotonic

from check_mini import check, dest, dice, positions


def column(compact, length):
    d = int(compact[0], 16)
    check(d > 0 and len(compact) == length+1, 'column')
    return [Q(int(x, 16), d) for x in compact[1:]]


def neg(v):
    return -v[0], -v[1], -v[2]


def contexts(k):
    for i in range(k+1):
        for o in ((0,) if i == k else (-1, 1)):
            for p in (0, 1):
                yield (i, o, p)


class Replay:
    def __init__(self, path, k, last):
        with lzma.open(path, 'rt') as f:
            data = json.load(f)
        check(data['last'] is last and data['k'] == k and k >= 0, 'wrong configuration')
        self.last, self.k = last, k
        self.sigma, self.first, self.second = column(data['summary'], 3)
        check(1 <= self.sigma <= 3*(1 << k) and 1 <= self.first <= 3*(1 << k)
              and self.second == self.first*self.sigma, 'opening moments')
        self.num = self.sigma.numerator
        self.den = self.sigma.denominator
        cuts = {}
        common = 1
        for i, o, p, *pack in data['cuts']:
            key = i, o, p
            check(key not in cuts and len(pack) == 3-p and p in (0, 1), key)
            cuts[key] = [column(c, 25) for c in pack]
            for line in cuts[key]:
                common = lcm(common, *(z.denominator for z in line))
        check(set(cuts) == set(contexts(k)), 'missing or extra layer')
        # Without a return to the bar every roll strictly reduces the
        # sum of the two distances. Taking does not consume a roll.
        self.unit = common * 36**50
        self.table, self.bar = {}, {}
        for key, values in cuts.items():
            i, o, p = key
            stake = 1 << (k-i)
            money = cuts[i, o, 0][0]
            for y, (a, b, c) in enumerate(zip(money, *values[-2:], strict=True), 1):
                self.bar[key, (25, y)] = (int(a*self.unit)*stake, int(b*self.unit)*stake,
                                          int(c*self.unit)*stake**2)
        self.bits = 0
        self.ties, self.splits = Counter(), Counter()
        self.decision = {}

    def prefer(self, x, y, kind, maximize=True):
        """Return the preferred vector on [0, 2^-bits], with exact endpoints."""
        if x == y:
            self.ties[kind] += 1
            return True
        a, b, c = x[0]-y[0], x[1]-y[1], x[2]-y[2]
        slope = c*self.den - b*self.num
        if not a:
            self.ties[kind] += 1
            if slope:
                self.splits[kind] += 1
            return slope >= 0 if maximize else slope <= 0
        if (a > 0 and slope < 0) or (a < 0 and slope > 0):
            diff = abs(a)*self.den
            if abs(slope) > diff << self.bits:
                self.bits = max(self.bits, abs(slope).bit_length()-diff.bit_length())
                if abs(slope) > diff << self.bits:
                    self.bits += 1
            check(abs(slope) <= diff << self.bits, 'segment crossing')
        return a > 0 if maximize else a < 0

    def pay(self, key, j):
        s = 1 - 2*key[2]
        g = self.unit*j
        return g, s*g, s*j*g

    def after(self, key, target):
        q, p = target
        i, o, side = key
        if not p:
            f = 1 if self.last else 2+(q >= 19)
            return self.pay(key, f << (self.k-i))
        rev = (i, -o, 1-side)
        return neg((self.bar if q == 25 else self.table)[rev, target])

    def move(self, key, state, roll):
        best = None
        for point in sorted(dest(*state, *roll)):
            v = self.after(key, point)
            if best is None or not self.prefer(best[0], v, 'move'):
                best = v, point
        return best

    def visit(self, key, state):
        i, o, p = key
        a = b = c = 0
        for d in dice:
            (x, y, z), _ = self.move(key, state, d)
            a += x
            b += y
            c += z
        check(a%36 == b%36 == c%36 == 0, 'inexact roll division')
        value = a//36, b//36, c//36
        if i and o >= 0:
            drop = self.pay(key, 1 << (self.k-i))
            # The offerer rolls after a take. Cube held by the opponent.
            take = self.table[(i-1, -1, p), state]
            accept = self.prefer(take, drop, 'response', maximize=False)
            doubled = take if accept else drop
            hold = self.prefer(value, doubled, 'offer')
            self.decision[key, state] = ('roll' if hold else 'double', 'take' if accept else 'pass')
            if not hold:
                value = doubled
        if state[0] == 25:
            check(value == self.bar[key, state], ('bar return', key, state))
        self.table[key, state] = value

    def verify(self):
        for i in range(self.k+1):
            keys = [k for k in contexts(self.k) if k[0] == i]
            for s in positions:
                for key in keys:
                    self.visit(key, s)
        check(len(self.table) == (2*self.k+1)*2*601, 'coverage')
        a = b = c = 0
        for d, e in dice:
            if d == e:
                continue
            side = int(d < e)
            (x, y, z), _ = self.move((self.k, 0, side), (24, 24), (d, e))
            sign = 1-2*side
            a += x*sign
            b += y*sign
            c += z*sign
        check(a == 0 and c*self.den == b*self.num, 'neutrality')
        check(Q(b, 30*self.unit) == self.first and Q(c, 30*self.unit) == self.second,
              'moment claims')

    def report(self):
        return dict(cap=1 << self.k, last=self.last, boards=len(self.table),
                    bar=len(self.bar), ordered=len(self.table)*36+30,
                    sigma=float(self.sigma), first=float(self.first), second=float(self.second),
                    radius_bits=self.bits, primary_ties=dict(self.ties), tilt_splits=dict(self.splits),
                    scale_bits=self.unit.bit_length(), denominator_bits=self.den.bit_length())


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('folder', type=Path)
    ap.add_argument('--max', type=int, default=6, dest='highest')
    ap.add_argument('--min', type=int, default=0, dest='lowest')
    ap.add_argument('--mode', choices=('last', 'original', 'both'), default='both')
    ap.add_argument('--summary', type=Path)
    args = ap.parse_args()
    start = monotonic()
    report = []
    for last in (False, True):
        name = 'last' if last else 'original'
        if args.mode not in ('both', name):
            continue
        for k in range(args.lowest, args.highest+1):
            db = Replay(args.folder/f'{name}-{k}.xz', k, last)
            db.verify()
            r = db.report()
            print(name, 1 << k, 'sigma', r['sigma'], 'radius 2^-', db.bits,
                  'cut rows', r['bar'], 'tilt splits', r['tilt_splits'],
                  'elapsed', round(monotonic()-start, 2), flush=True)
            report.append(r)
            del db
    print('pre-roll rows', sum(r['boards'] for r in report),
          'all ordered rolls incl opening', sum(r['ordered'] for r in report),
          'bar returns', sum(r['bar'] for r in report))
    if args.summary:
        args.summary.write_text(json.dumps(report, indent=2, sort_keys=True)+'\n')


if __name__ == '__main__':
    main()
