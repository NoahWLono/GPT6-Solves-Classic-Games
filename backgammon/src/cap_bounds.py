"""Proved score concentration at any cube cap, including a disabled cube.

The Lean inequality in HeatEntropy bounds a power of the winning probability.
Apply it with a rational tilt. All rounding of the upper bound is upwards.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from math import isqrt

from match_bounds import Directed, ONE, smaller
from post_query import decimal
from check_mini import check


def root_ceil(n, degree):
    check(n >= 0 and degree in (2, 3), 'root arguments')
    if degree == 2:
        a = isqrt(n)
    else:
        if not n:
            return 0
        a = 1 << ((n.bit_length()+2)//3)
        while True:
            b = (2*a+n//(a*a))//3
            if b >= a:
                break
            a = b
    check(a**degree <= n < (a+1)**degree, 'integer root')
    return a+int(a**degree != n)


def root_upper(directed, pair, degree):
    m, e = pair
    q, r = divmod(e, degree)
    # The remainder r is small even if the decimal exponent has many digits.
    s = directed.prec
    return directed.normalize(root_ceil(m*10**(r+degree*s), degree), q-s)


def parameters(n, m, cap):
    check(n > 0 and m > 0, 'positive away scores required')
    check(cap > 0 and not cap & (cap-1), 'cube cap must be a power of two')
    d = 3*cap
    a = n-(5 if cap == 1 else 1)*d
    if a <= m:
        return a, Q(0)
    w = Q(a-m, a+m)
    if d < 24:
        bound = Q(8, 7) if cap == 1 else Q(25, 24)
        w = min(w, bound**d-1)
    # For d >= 24, (1+1/24)^d >= 2.
    return a, w


def bound(n, m, cap, digits=18):
    """Upper endpoint for side n-away, and the rational w used."""
    check(1 <= digits <= 300, '1..300 digits')
    a, w = parameters(n, m, cap)
    if n == m:
        return (5, -1), w
    trivial = (5, -1) if n > m and cap > 1 else ONE
    if not w:
        return trivial, w
    u = Directed(digits + len(str(n)) + 12, True)
    value = u.product(u.power(1/(1+w), a), u.power(1/(1-w), m))
    value = root_upper(u, value, 3)
    for _ in range(cap.bit_length()-1):
        value = root_upper(u, value, 2)
    return smaller(trivial, Directed(digits, True).normalize(*value)), w


def power_check(n, m, cap, w, num, den):
    """Direct integer cross-check. Cost linear in the scores in bits or more."""
    a, _ = parameters(n, m, cap)
    p, q = w.numerator, w.denominator
    d = 3*cap
    if not (a >= 0 and 0 <= p < q and 0 <= num <= den and den > 0):
        return False
    top, bot = (8, 7) if cap == 1 else (25, 24)
    return (q+p)*bot**d <= top**d*q and (
        den**d * q**(a+m) <= num**d * (q+p)**a * (q-p)**m)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('n', type=int, help='larger positive distance')
    ap.add_argument('m', type=int, help='smaller positive distance')
    ap.add_argument('--cap', type=int, required=True, help='maximum cube, 1 for cubeless')
    ap.add_argument('--digits', type=int, default=18)
    args = ap.parse_args()
    n, m = max(args.n, args.m), min(args.n, args.m)
    try:
        value, w = bound(n, m, args.cap, args.digits)
    except ValueError as error:
        ap.error(str(error))
    print('first' if n == args.n else 'second', 'player win probability at most', decimal(value))
    print('tilt', w, 'largest single-game award', 3*args.cap)


if __name__ == '__main__':
    main()
