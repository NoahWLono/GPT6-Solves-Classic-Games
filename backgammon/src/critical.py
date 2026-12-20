"""Exact lower bounds from the integrated biased race, at sufficient cube caps.

For r greater than one, every result depends on the unproved hypothesis
rho >= r. The comparison with r=1 is always available separately.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import comb

from post_query import DecimalBound, decimal


def bank(n: int, m: int, r: Q = Q(1)) -> Q:
    """r times the mean positive surplus m minus losses before success n."""
    if min(n, m) < 0 or not 1 <= r <= 2:
        raise ValueError("nonnegative distances and 1 <= r <= 2 required")
    u, v = r.numerator, r.denominator
    if not n or not m:
        return r * m
    if u*m == v*n:
        return Q(n * comb(n+m-1, n) * u**n * v**(m-1), (u+v)**(n+m-1))
    # Integer Horner evaluation of the terminating negative binomial sum.
    total, term = m, 1
    for i in range(1, m):
        term = term * (n+i-1) * v // i
        total = (u+v) * total + (m-i)*term
    return Q(u**(n+1)*total, v*(u+v)**(n+m-1))


def lower(n: int, m: int, r: Q = Q(1)) -> Q:
    if min(n, m) < 1:
        raise ValueError("positive distances required")
    return bank(n, m, r) / (14*max(n, m))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('n', type=int)
    p.add_argument('m', type=int)
    p.add_argument('--assume', type=Q, metavar='R', help='also assume rho >= R')
    p.add_argument('--digits', type=int, default=18)
    p.add_argument('--fraction', action='store_true', help='also print small exact bounds')
    a = p.parse_args()
    if not 1 <= a.digits <= 300 or min(a.n, a.m) <= 0:
        p.error('choose positive distances and 1..300 digits')
    if a.assume is not None and not 1 <= a.assume < Q(109773, 100000):
        p.error('R must be consistent with 1 <= rho < 1.09773')
    print('sufficient cube cap, pre-Crawford opening', a.n, 'away against', a.m, 'away')
    for r in [Q(1)] + ([a.assume] if a.assume and a.assume > 1 else []):
        f = lower(a.n, a.m, r)
        label = 'unconditional' if r == 1 else f'conditional on rho >= {r}'
        d = DecimalBound(a.digits, False).convert(f)
        print(label, 'integrated lower bound', decimal(d))
        if a.fraction:
            if f.denominator.bit_length() < 13000:
                print('exact lower bound', f)
            else:
                print('exact denominator has', f.denominator.bit_length(), 'bits')


if __name__ == '__main__':
    main()
