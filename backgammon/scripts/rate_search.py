"""Search for rationally checkable upper bounds using SciPy HiGHS.

Each line is a self-contained certificate. Replaying the saved lines
requires neither NumPy nor SciPy, nor the solver's numerical choices.
"""
from argparse import ArgumentParser
from math import expm1, log1p
from pathlib import Path
from sys import path

import numpy as np
from scipy.optimize import linprog

path.insert(0, str(Path(__file__).resolve().parents[1]/'src'))
from check_rates import verify

SCALE = 2**52


def solve(A, B, levels):
    u, v = log1p(1/A), -log1p(1/B)
    basis = np.eye(levels+2)
    x = y = basis[0]
    slack = basis[-1]
    delay = 0*x
    rows = []
    # The initial two weights are one. At each stake the next
    # unknown is how much of the second weight to assign to taking.
    for i, t in enumerate(basis[1:-1]):
        s = 1 << i
        rows.append(t-y)
        stop = i+1 == levels
        carry = delay+expm1(u*s)*(y-t)
        for j in (s, 2*s, 3*s):
            a, b = expm1(u*j), expm1(v*j)
            margin = slack*a
            rows.extend([x*a+y*b+delay+margin, y*a+x*b+delay+margin])
            if stop:
                rows.extend([x*a+t*expm1(v*2*j)+carry+margin,
                             t*expm1(u*2*j)+x*b+carry+margin])
            elif i:
                rows.extend([x*a-y+delay+margin, y*expm1(u*2*j)-x+delay+margin])
        x, y, delay = t, x, carry
    rows = np.array(rows)
    rows /= np.max(np.abs(rows), axis=1)[:, None]
    result = linprog(-slack[1:], A_ub=rows[:, 1:], b_ub=-rows[:, 0], bounds=(0, 1),
                     method='highs', options={'primal_feasibility_tolerance': 1e-10})
    if not result.success:
        return None
    x = y = SCALE
    z = 2*SCALE
    plan = []
    for i, value in enumerate(result.x[:-1]):
        s = 2**i
        t = min(y, round(value*SCALE))
        denominator = A**s
        z -= ((y-t)*(A+1)**s+denominator-1)//denominator
        plan.append((t, z))
        x, y = t, x
    try:
        verify(A, B, SCALE, plan)
    except ValueError:
        return None
    return plan


def candidates():
    # Small powers for practical scores. Longer plans approach the
    # limiting proportional deficit at the expense of a smaller base.
    for a in [*range(10, 41), 44, 48, 52, 56, 64, 75, 88, 100, 125, 160, 220, 320, 480, 800]:
        yield a, 2, a
    for a in (40, 50, 60, 64, 72, 80, 90, 95, 110, 125, 160, 200, 250, 320, 500, 700, 900, 1200, 1500, 2400):
        yield a, 3, a
    for a in (500, 800, 1024, 1600, 2048, 2500, 5280, 8000, 13000):
        yield a, 5, a
    for i, j, d in [(26000, 20000, 7), (52000, 40000, 7),
                    (258000, 200000, 9), (2570000, 2000000, 11)]:
        yield i, d, j


def find(A, depth, upper):
    lo, hi = 0, upper+1
    best = None
    while lo+1 < hi:
        mid = (lo+hi)//2
        trial = solve(A, mid, depth)
        if trial:
            lo, best = mid, trial
        else:
            hi = mid
    return lo, best


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--one', nargs=3, type=int, metavar=('A', 'B', 'LEVELS'))
    arg = parser.parse_args()
    if arg.one:
        a, b, d = arg.one
        p = solve(a, b, d)
        if p is None:
            parser.error('no verified plan returned')
        print(a, b, SCALE, *(v for pair in p for v in pair))
        return
    best = {}
    for a, depth, upper in candidates():
        b, trial = find(a, depth, upper)
        if trial and b > best.get(a, (0, None))[0]:
            best[a] = b, trial
    for a, (b, p) in sorted(best.items()):
        print(a, b, SCALE, *(v for pair in p for v in pair))


if __name__ == '__main__':
    main()
