"""Independent exact integer spot checks and printable capped probabilities."""
from fractions import Fraction as Q

from cap_bounds import bound, power_check
from post_query import decimal
from check_mini import check

if __name__ == '__main__':
    for n, m in [(10900, 10000), (109000, 100000)]:
        for c in (1, 2, 4, 8, 16, 32, 64):
            value, w = bound(n, m, c, 12)
            a, e = value
            r = a*Q(10)**e
            source = 'score order'
            if c == 1 or r < Q(1, 2):
                check(power_check(n, m, c, w, r.numerator, r.denominator), (n, m, c))
                source = 'direct integer power check'
            print(n, m, 'cap', c, 'tilt', w, 'upper', decimal(value), source, flush=True)
    for n, m in [(1001000, 1000000), (11*10**50, 10**51)]:
        value, w = bound(n, m, 64, 15)
        print(n, m, 'cap 64 upper', decimal(value), 'directed arithmetic')
