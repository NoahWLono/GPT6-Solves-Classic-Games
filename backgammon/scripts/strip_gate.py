"""A uniform contribution from a two-point leader win in one-checker play.

Rechecks the optimal polynomial certificate before evaluating any margin.
No dependency on a solver, neural model or floating-point comparison.
"""
import sys
from pathlib import Path
from fractions import Fraction as Q
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'src'))
from check_post_rate import Independent
from check_mini import dest, dice, check


def verify_gate(path):
    table = Independent(path)
    table.verify()
    checks = []
    for r in dice:
        if r[0] <= r[1]:
            continue
        choices = dest(24, 24, *r)
        check(len(choices) == 1, ('non-unique opening', r))
        board, = choices
        # 6-6 immediately wins an ordinary gammon for the leader.
        if not all(p == 0 and 1 <= q <= 18 for q, p in dest(*board, 6, 6)):
            continue
        # If the leader offers first, the trailer can take and then
        # play the entire game at the dead two cube without redoubling.
        center, paid = (table.db[c, 1, board] for c in (1, 2))
        delta = [b-a for a, b in zip(center, paid, strict=True)]
        lo = sum(z * (a if z >= 0 else b)
                 for z, a, b in zip(delta, table.lo, table.hi, strict=True))
        bound = Q(lo, table.d * table.q**6)
        check(bound > Q(1, 36), ('offer advantage too small', r, board))
        checks.append((r, board, bound))
    check(len(checks) == 10, len(checks))
    for r, board, margin in checks:
        print('opening', r, 'leader rolls from', board, 'lower gap in millionths',
              int(10**6 * margin))
    print('verified witnesses', len(checks), 'uniform coefficient', Q(len(checks), 30*36))
    return checks


def actual():
    # make check-post independently reconstructs the index first.
    from check_second import prices
    from check_post_family import plan, coefficients, dot
    from math import lcm
    root = Path('certs')
    cfg = plan(root/'postfamily')
    first, P, h = prices(root, len(cfg['prefix'])+6)
    check(min(h) >= 0 and first+5 <= len(P)-1, 'tail')
    # For n >= first use just the stationary chart, with six base
    # scores. From first+6 the differences are combinations of these
    # same differences using h as common nonnegative weights.
    min_gain = Q(1)
    near_misses = []
    for n in range(1, first+6):
        chart = cfg['prefix'][n-1] if n < first else cfg['tail']
        d, db = coefficients(root/'postfamily'/chart)
        D = lcm(*(x.denominator for x in P[max(0, n-6):n+1]))
        v = [int(D * P[max(0, n-j)]) for j in range(1, 7)]
        # Check Crawford's opening as a fixed linear combination, for
        # all actual scores through the six seeds of its stable chart.
        total = 0
        for r in dice:
            if r[0] == r[1]: continue
            p = int(r[0] < r[1])
            board, = dest(24, 24, *r)
            total += dot(db[0, 1-p, board], v)
        den = int(P[n] * D) * d
        check(50*total >= 31*30*den, ('Crawford lower bound', n))
        if n >= 4:
            check(108 * P[n-4] >= 109 * P[n], ('four-score separation', n))
        if n < 12: continue
        for k in range(14, 19):
            u = dot(db[1, 1, (24, k)], v)
            w = dot(db[2, 1, (24, k)], v)
            den = int(P[n] * D) * d
            if 36*(w-u) < den:
                near_misses.append((n,k))
            if n < 18: continue
            check(36*(w-u) >= den, ('actual price gap', n, k))
            min_gain = min(min_gain, Q(w-u, den))
    check(near_misses == [(13,18)], 'early exception')
    print('rejected early gate', near_misses, 'covered instead by the elementary bound')
    print('Crawford ratio at least 31/50, four-score separation factor at least 109/108')
    print('verified finite-score gates from 18 through', first+5,
          'least gap in millionths of P_n', int(10**6 * min_gain))
    print('tail via six positive linear combinations of prices from', first)


if __name__ == '__main__':
    verify_gate(Path('certs/post1.rate.xz'))
    actual()
