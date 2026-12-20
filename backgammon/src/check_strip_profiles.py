"""Independent exact replay of the one-checker limiting policy profiles.

An indicator coefficient is supplied for every possible game award under
the profile. Check the signed differences of the winning coefficients
at the algebraic rate, and all nine equalities at the selected actions.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction as Q
import json
import lzma
from pathlib import Path

from check_mini import check, dest, dice, positions
from check_post_rate import Independent, product, total

AWARDS = (1, 2, 3, 4, 6, -2, -3, -4, -6)
POWERS = AWARDS[:5]
STAKES = (1, 2, 4, 8, 16, 32, 64)


class Band:
    def __init__(self, folder, stake, rate):
        raw = json.loads(lzma.decompress((folder/f'{stake}.xz').read_bytes()))
        check(raw['format'] == 'strips-v1', 'format')
        d = self.d = int(raw['scale'], 16)
        check(d > 0, 'scale')
        self.keys = [(c, p, s) for c in (1,2) for p in (0,1) for s in positions]
        self.db = {}
        for key, row in zip(self.keys, raw['rows'], strict=True):
            v = tuple(int(z, 16) for z in row)
            check(len(v) == 9 and min(v) >= 0 and sum(v) == d, ('probabilities', key))
            self.db[key] = v
        self.unit = {j: tuple(d * int(i == j) for i in AWARDS) for j in AWARDS}
        self.stats = Counter()
        self.stake = stake
        a,b,q = rate.a**stake, rate.b**stake, rate.q**stake
        if stake == STAKES[-1]:
            self.until = a // q
            check(self.until > 1, 'tail threshold')
        else:
            self.until = 0
            # A small dyadic enclosure of the power, rounded outwards.
            e = 1 << 128
            self.lo = tuple((a*e//q)**j * e**(6-j) for j in POWERS)
            self.hi = tuple(((b*e+q-1)//q)**j * e**(6-j) for j in POWERS)
        self.signed = set()

    def order(self, u, v, key):
        if u == v:
            self.stats['identical'] += 1
            return 0
        z = tuple(a-b for a,b in zip(u[:5],v[:5],strict=True))
        check(any(z), ('identity only in winning weights', self.stake, key))
        if self.until:
            # Prove one strict sign on the whole half-line by Horner.
            sign = 1 if next(w for w in reversed(z) if w) > 0 else -1
            acc = 0
            for w in (z[4],0,z[3],z[2],z[1],z[0]):
                acc = self.until*acc + sign*w
                check(acc >= 0, ('Horner obstruction', self.stake, key))
            check(acc > 0, 'non-strict tail')
        else:
            low = sum(x*(a if x >= 0 else b) for x,a,b in zip(z,self.lo,self.hi,strict=True))
            high = sum(x*(b if x >= 0 else a) for x,a,b in zip(z,self.lo,self.hi,strict=True))
            check(low > 0 or high < 0, ('failed bracket', self.stake, key))
            sign = 1 if low > 0 else -1
        self.stats['strict'] += 1
        self.signed.add(product(sign,tuple(a-b for a,b in zip(u,v,strict=True))))
        return sign

    def move(self,c,p,s,r):
        best = None
        for a,b in sorted(dest(*s,*r)):
            j = c*(2+(a >= 19))
            price = self.db[c,1-p,(a,b)] if b else self.unit[-j if p else j]
            if best is None or self.order(price, best[0], (c,p,s,r)) == 1-2*p:
                best = price,(a,b)
            else:
                if price == best[0] and b:
                    self.stats['live_identity'] += 1
        return best

    def row(self,c,p,s):
        roll = total(self.move(c,p,s,d)[0] for d in dice)
        action = 'roll'
        selected = roll
        if c == 1 and p == 0:
            accepted = self.db[2,0,s]
            take = self.order(accepted, self.unit[1], ('response',s)) <= 0
            ask = product(36, accepted if take else self.unit[1])
            if self.order(ask, roll, ('offer',s)) > 0:
                selected,action = ask,'double'
            action += '/take' if take else '/pass'
        check(selected == product(36, self.db[c,p,s]), ('wrong action vector',c,p,s))
        return action

    def verify(self):
        for c,p,s in self.keys:
            self.stats[self.row(c,p,s)] += 1
            # A leader about to win on every roll is the only case with
            # no positive trailer award, also in the dead two field.
            check((sum(self.db[c,p,s][:5]) == 0) == (p == 1 and s[0] <= 3),
                  ('winning support', c,p,s))
        opening = total(self.move(1, int(i<j), (24,24), (i,j))[0] for i,j in dice if i != j)
        check(sum(opening) == 30*self.d, 'opening mass')
        print('stake', self.stake, 'ray from', self.until or '-',
              'unique tests', len(self.signed), 'actions', dict(self.stats), flush=True)
        return [Q(q,30*self.d) for q in opening]


def verify(folder, root, out=None):
    r = Independent(root/'post1.rate.xz')
    polynomial = r.verify()
    check(polynomial == list(map(int,(root/'post1.poly').read_text().split())), 'root mismatch')
    for c in STAKES:
        layer = Band(folder,c,r)
        opening = layer.verify()
        if c == 1:
            first = opening
            check(first[:5] == [Q(polynomial[j], -polynomial[0]) for j in POWERS],
                  'different opening model')
            check(first[5] >= Q(1,108), 'missing two-point losses')
    print('h and b in award order', AWARDS)
    print('opening, approximate',list(map(float, first)))
    if out:
        out.write_text(''.join(f'{j} {q.numerator:x} {q.denominator:x}\n'
                               for j,q in zip(AWARDS,first,strict=True)))
    return first


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('folder', type=Path)
    ap.add_argument('--root', default=Path('certs'), type=Path)
    ap.add_argument('--out', type=Path)
    args = ap.parse_args()
    verify(args.folder,args.root,args.out)


if __name__ == '__main__':
    main()
