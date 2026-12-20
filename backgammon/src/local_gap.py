"""Exact local root test for an unlimited cube at one physical board.

The four input prices are means conditional on a nonempty turn. Both
players use roller signs, with a SINGLE solution of the named-player
equations for the continuation. The caller must justify the input bounds.
"""
import argparse
from dataclasses import dataclass
from fractions import Fraction as Q
from itertools import product


@dataclass(frozen=True)
class Data:
    p: Q
    m: Q
    n: Q

    def floor(self, t):
        den = 1-self.p*t.p
        if den <= 0:
            raise ValueError('locked block')
        return (self.n-self.p*t.m)/den

    def reply(self, t, y):
        return max(self.floor(t), min(Q(1), 2*(self.m-self.p*y)))

    def endpoints(self, t):
        a = self.reply(t, max(t.floor(self), Q(1)))
        b = self.reply(t, t.floor(self))
        bias = 2*self.m-4*self.p*t.m
        slope = 4*self.p*t.p
        if slope < 1:
            root = max(a, min(b, bias/(1-slope)))
            return root, root
        lo = a if bias+slope*a <= a else b
        hi = b if bias+slope*b >= b else a
        return lo, hi

    def roots(self, t):
        """Ascending in the first component. Reject a continuum explicitly."""
        lo, hi = self.endpoints(t)
        candidates = {lo, hi}
        if lo != hi:
            den = 1-4*self.p*t.p
            if not den:
                raise ValueError(f'continuum from {lo} to {hi}')
            candidates.add((2*self.m-4*self.p*t.m)/den)
        return [(x, y) for x in sorted(candidates)
                if self.reply(t, y := t.reply(self, x)) == x]


def interval(text):
    ends = text.split('..')
    if len(ends) > 2:
        raise ValueError('expected a rational number or lo..hi')
    lo, hi = Q(ends[0]), Q(ends[-1])
    if not -3 <= lo <= hi <= 3:
        raise ValueError('prices must be ordered in [-3,3]')
    return lo, hi


def region(faces, m, n):
    if faces not in range(7):
        raise ValueError('blocked faces must be between 0 and 6')
    if m[0] > n[1]:
        raise ValueError('owner ordering impossible')
    p = Q(faces**2, 36)
    if p == 1 and any(m+n):
        raise ValueError('use zeros when there is no moving turn')
    # Intersect the marginals with ownership order before testing.
    return (Data(p,(1-p)*m[0],(1-p)*max(m[0],n[0])),
            Data(p,(1-p)*min(m[1],n[1]),(1-p)*n[1]))


def spread(x, y):
    """Range containing the local width over both input boxes."""
    low, high = x
    other_low, other_high = y
    a, b = low.endpoints(other_high)
    c, d = high.endpoints(other_low)
    return max(Q(0), b-c), d-a


def census():
    # Each ordered pair (blocked dice of player 0, blocked dice of player 1).
    # Use a coarser price grid than production for a small deterministic test.
    for i, j in product(range(7), repeat=2):
        if i == j == 6:
            continue
        def inputs(f):
            g = [Q(k,4) for k in range(-12,13)] if f < 6 else [Q(0)]
            for m in g:
                for n in (m, m+Q(1,4)) if f < 6 and m < 3 else (m,):
                    yield region(f, (m,m), (n,n))[0]
        count = cases = 0
        for s,t in product(inputs(i),inputs(j)):
            cases += 1
            points = s.roots(t)
            if len(points) > 1:
                count += 1
            if not 1 <= len(points) <= 3:
                raise ArithmeticError('root count')
            if len(points)>1 and (not s.m>0 or not t.m>0 or sorted((i,j)) not in ([4,5],[5,5])):
                raise ArithmeticError('impossible multiple price')
        print(i, j, cases, count)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('data', nargs='*', help='blocked0 blocked1 m n M N, each price exact or lo..hi')
    p.add_argument('--census', action='store_true', help='synthetic quarter-price test')
    a = p.parse_args()
    if a.census:
        census()
        return
    if len(a.data) != 6:
        p.error('supply two counts and four conditional means')
    i, j = map(int, a.data[:2])
    m, n, u, v = map(interval, a.data[2:])
    x, y = region(i,m,n), region(j,u,v)
    print('slope',4*x[0].p*y[0].p)
    print('possible local spreads for roller 0',*spread(x,y))
    print('possible local spreads for roller 1',*spread(y,x))
    if x[0] == x[1] and y[0] == y[1]:
        for z,w in x[0].roots(y[0]):
            print('local pair',z,w)
    print('Conditional on the input prices enclosing one named-player solution.')


if __name__ == '__main__':
    main()
