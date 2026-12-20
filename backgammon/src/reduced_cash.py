"""Charged sweeps and exact sparse recovery on reduced contact games.

The four contexts in each orientation are opponent-owned, roller-owned,
ordinary center and Jacoby center. Both centers lead to the same owned
game after a take. Values stay in the designated player's signs.
"""
from argparse import ArgumentParser
from collections import Counter
from math import lcm
from pathlib import Path

from eliminate import solve
from reduced import Game


def make(home):
    g = Game(home, 2)
    n = len(g.boards)
    # Each choice is a next-state index or a negative index into terminal
    # values [-3,-2,-1,1,2,3] at the end of an evaluation vector.
    rows = []
    for other in (0, 1):
        for right, target in enumerate((1, 0, 2, 3)):
            start = ((1-other)*4+target)*n
            for row in g.graph:
                def code(z):
                    if z >= 0:
                        return start+z
                    val = 1 if right == 3 else -z
                    return -3-val if other else val-4
                rows.append(tuple(tuple(code(z) for z in choices) for choices in row))
    return g, rows


def run_turn(g, rows, x, den, freeze=False, record=False):
    n = len(g.boards)
    terminals = (-3, -2, -1, 1, 2, 3)
    v = x+[z*den for z in terminals]
    out, policy, menus = [], [], []
    for k, (a, b, c) in enumerate(rows):
        other = k >= 4*n
        take = min if other else max
        base = (4*n if other else 0)+k % n
        A = take(a, key=v.__getitem__)
        B = take(b, key=v.__getitem__)
        C = take(c, key=v.__getitem__)
        roll = v[A]+2*v[B]+v[C]
        how = 0
        if record:
            menus.extend(tuple(v[j] for j in opt) for opt in (a, b, c) if len(opt)>1)
        if k != base:
            passed = (-4 if other else 4)*den
            raised = 2*out[base]
            reply = max(passed, raised) if other else min(passed, raised)
            if record:
                menus.extend([(passed, raised), (roll, reply)])
            if (reply < roll if other else reply > roll):
                how = 1 if passed == reply else 2
                roll = reply
        out.append(roll)
        if freeze:
            if not how:
                policy.append((A, B, C))
            elif how == 1:
                policy.append((-4 if other else -3,)*3)
            else:
                policy.append(policy[base]*2)
    return out, policy, menus


def proposal(g, rows, v, scale):
    # Frozen equations have diagonal 4, stochastic weights 1,2,1
    # once for an ordinary roll, twice for a take.
    _, frozen, _ = run_turn(g, rows, v, scale, freeze=True)
    terms = (-3, -2, -1, 1, 2, 3)
    matrix = []
    for i, choices in enumerate(frozen):
        line = Counter({i:4})
        b = 0
        for j, k in enumerate(choices):
            w = 2 if j % 3 == 1 else 1
            if k >= 0:
                line[k] -= w
            else:
                b += w*terms[k]
        matrix.append((line, b))
    prices, stats = solve(matrix)
    den = lcm(*(z.denominator for z in prices))
    nums = [z.numerator*(den//z.denominator) for z in prices]
    return nums, den, stats


def verify(g, rows, x, den, v, scale):
    if min(x)<-3*den or max(x)>3*den or min(v)<=-4*scale:
        return 'range'
    nxt, _, exact = run_turn(g, rows, x, den, record=True)
    if any(z!=4*y for z,y in zip(nxt,x)):
        return 'Bellman'
    _, _, guards = run_turn(g, rows, v, scale, record=True)
    for a, b in zip(exact, guards, strict=True):
        for u in a:
            if any(u<w and u*scale>=q*den for w,q in zip(a,b)):
                return 'gap'
    return 'pass'


def generate(home, path, limit):
    g, rows = make(home)
    drift, _ = g.drift()
    n = len(g.boards)
    v = [-4]*len(rows)
    scale = 1
    print('boards', n, 'states', len(rows), 'weightMax', max(drift), flush=True)
    for k in range(limit+1):
        if k>=8 and (k & (k-1)==0 or k==limit):
            try:
                x, den, stats = proposal(g, rows, v, scale)
            except ArithmeticError as e:
                print('trial', k, str(e), flush=True)
            else:
                status = verify(g, rows, x, den, v, scale)
                print('trial', k, status, 'bits', den.bit_length(), stats, flush=True)
                if status == 'pass':
                    break
        update, _, _ = run_turn(g, rows, v, scale)
        scale *= 4
        fee = 1 << (k+2)
        v = [max(-4*scale,z-fee) for z in update]
    else:
        raise ArithmeticError('no certificate before the search limit')
    with path.open('w') as out:
        print('DSRC1', home, k, den, file=out)
        for i, (a,b) in enumerate(g.boards):
            print(*a,*b,drift[i],*(x[i+j*n] for j in range(8)), file=out)
    print('asymmetric', sum(u!=-z for u,z in zip(x[:4*n],x[4*n:])), flush=True)


if __name__ == '__main__':
    cmd = ArgumentParser(description=__doc__)
    cmd.add_argument('home',type=int,choices=(1,2))
    cmd.add_argument('path',type=Path)
    cmd.add_argument('--limit',type=int,default=2048)
    args = cmd.parse_args()
    generate(args.home, args.path, args.limit)
