"""Evaluate checked geometric upper bounds for the standard match opening."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from check_rates import read, require
from check_split import read as read_split
from match_bounds import Directed, combined, smaller
from post_query import decimal


def order(pair):
    """Exact comparison key for normalized, fixed-precision upper decimals."""
    m, e = pair
    if m <= 0:
        raise ValueError('strictly positive bounds expected')
    return len(str(m))+e, str(m).rstrip('0')


def candidates(n, m, digits, plans):
    require(min(n, m)>0 and 1 <= digits <= 300, 'positive scores and 1..300 digits')
    hi = Directed(digits+len(str(max(n, m)))+16, True)
    display = Directed(digits, True)
    for a, b in plans:
        value = hi.product(hi.power(Q(a, a+1), n), hi.power(Q(b+1, b), m-1))
        yield display.normalize(*value), (a, b)


def best(n, m, digits=18, plans=None):
    if plans is None:
        plans = sorted(read().keys() | read_split().keys())
    return min(candidates(n, m, digits, plans), key=lambda z: order(z[0]))


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('n', type=int)
    p.add_argument('m', type=int)
    p.add_argument('--digits', type=int, default=18)
    p.add_argument('--series', action='store_true',
                   help='also intersect with order, Crawford and the two fair series')
    a = p.parse_args()
    n, m = max(a.n, a.m), min(a.n, a.m)
    (upper, (x, y)) = best(n, m, a.digits)
    print('at', n, 'away against', m, 'away')
    print('geometric upper from', x, y, 'is', decimal(upper))
    if a.series:
        lo, hi = combined(n, m, a.digits)
        upper = smaller(hi, upper)
        print('joint interval', decimal(lo), decimal(upper))
    else:
        upper = smaller(upper, (5, -1))
    print('upper for first side' if a.n >= a.m else 'upper for second side', decimal(upper))


if __name__ == '__main__':
    main()
