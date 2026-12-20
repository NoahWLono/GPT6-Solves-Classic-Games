"""Generate standard backgammon opening bounds by integer comparisons.

The untrusted search proposes dyadic prices and rational take fractions.
A submitted table can be checked independently or in the Lean kernel.
No sampling, external tables, or models of optimal play are involved.
"""
from argparse import ArgumentParser
from fractions import Fraction
from math import gcd
from typing import NamedTuple


class Claim(NamedTuple):
    v: int
    x: int = 0
    y: int = 0
    a: int = 0
    b: int = 0


def mixtures(win, loss, drop, paid_win, paid_loss):
    """Yield the two endpoints and possible kinks of the unrounded objective."""
    yield 1, 1
    for free, paid in ((win, paid_win), (loss, paid_loss)):
        num, den = free-drop, paid-drop
        if 0 < num < den or den < num < 0:
            g = gcd(num, den)
            yield abs(num)//g, abs(den)//g
    yield 0, 1


def select(win, loss, drop, paid_win, paid_loss):
    """Round both terminal targets down. A zero take requires constant units."""
    best = Claim(drop)
    for a, b in mixtures(win, loss, drop, paid_win, paid_loss):
        q = (b-a)*drop
        x = min(win, (q+a*paid_win)//b)
        y = min(x, loss, (q+a*paid_loss)//b)
        if a == 0 and x != y:
            continue
        v = (x+y)//2
        if v > best.v:
            best = Claim(v, x, y, a, b)
    return best


def stream(nmax, mmax, bits=96):
    """Retain just earlier prices for comparison across 1, 2, 3 times powers of two."""
    if min(nmax, mmax) < 0 or bits < 1:
        raise ValueError("need nonnegative distances and at least one fractional bit")
    s = 1 << bits
    prev = [Claim(s)]*(mmax+1)
    yield prev
    prices = [[s]*(mmax+1)]
    for n in range(1, nmax+1):
        row = [Claim(0)]
        length = (n-1).bit_length()
        awards = sorted({f << i for i in range(length) for f in (1, 2, 3) if f << i < n})
        for m in range(1, mmax+1):
            if m == 1:
                c = Claim(s >> n)
            elif n == 1:
                e = 1+(max(0, m-3)+5)//6
                c = Claim(s-max(1, s >> e))
            else:
                c = select(prev[m].v, row[max(m-3, 0)].v, row[m-1].v,
                           prices[n-2][m], row[max(m-6, 0)].v)
                if n <= m and 2*c.v <= s:
                    c = Claim(s//2)
                if n > m:
                    pair = min(prices[n-j][m] + row[max(m-j, 0)].v for j in awards)
                    val = min(s, pair)//2
                    if val > c.v:
                        c = Claim(val, a=length)
            row.append(c)
        yield row
        prices.append([c.v for c in row])
        prev = row


def interval(n, m, bits=96):
    if min(n, m, bits) < 1:
        raise ValueError('positive distances and precision required')
    if n == m:
        return Fraction(1, 2), Fraction(1, 2)
    if n < m:
        a, b = interval(m, n, bits)
        return 1-b, 1-a

    def value(i, j):
        for row in stream(i, j, bits):
            pass
        return Fraction(row[j].v, 1 << bits)

    return value(n, m), 1-value(m, n)


def write_book(rows, size, bits, output):
    print('DS-envelope-v1', size, bits, file=output)
    for row in rows:
        print(' '.join(','.join(str(z) for z in (c if c.b or c.a else (c.v,))) for c in row),
              file=output)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('n', type=int)
    p.add_argument('m', type=int, nargs='?')
    p.add_argument('--bits', type=int, default=96)
    p.add_argument('--book', help='write a square certificate with both scores through n')
    a = p.parse_args()
    if a.book:
        if a.m is not None or a.n < 1 or a.bits < 1:
            p.error('use positive n, --bits B and --book FILE')
        with open(a.book, 'w', encoding='ascii') as output:
            write_book(stream(a.n, a.n, a.bits), a.n, a.bits, output)
    else:
        if a.m is None or min(a.n, a.m, a.bits) < 1:
            p.error('use positive n m and --bits B')
        lo, hi = interval(a.n, a.m, a.bits)
        print('standard fresh match probability, first side', a.n, 'away against', a.m, 'away')
        print('exact interval', lo, hi)


if __name__ == '__main__':
    main()
