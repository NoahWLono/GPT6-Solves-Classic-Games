"""Exact cubeless money query, including gammons, in six-point homes."""
from argparse import ArgumentParser
from fractions import Fraction as Q
import os
import struct
import subprocess

from query import active, parse
from rules import plays, side
from verify import boards, ROLLS

SCALE = 36**71
BASE = 36**6


def price(words):
    if len(words) != 12:
        raise ValueError('digits')
    v = 0
    for w in words:
        if not 0 <= w < BASE:
            raise ValueError('noncanonical price')
        v = v * BASE + w
    e = Q(v, SCALE) - 2
    if abs(e) > 2:
        raise ValueError('equity range')
    return e


def raw(file, a, b, n):
    """O(1) random access to an optional regenerated dump, live boards only."""
    i = min(a, b)
    if not 1 <= i <= max(a, b) < n:
        raise ValueError('board ID')
    start = (n-1)**2 - (n-i)**2
    index = start + (b-a if a == i else n-i+a-i-1)
    file.seek(48*index)
    return price(struct.unpack('<12I', file.read(48)))


def solve(x, y, dump=None, n=None):
    if not x or not y or min(*x,*y)<1 or max(*x,*y)>6 or max(len(x),len(y))>15:
        raise ValueError('live six-point home boards required')
    if n is None:
        n = 15 if dump else max(len(x),len(y))
    if not max(len(x),len(y)) <= n <= 15:
        raise ValueError('bad checker limit')
    rank = {row:i for i,row in enumerate(boards(n))}
    a,b = rank[tuple(sorted(x))],rank[tuple(sorted(y))]
    all_rolls = {}
    keys = set()
    for roll in ROLLS:
        actions = {}
        for tr,(after,_) in plays((side(*x),side(*y)),roll):
            k = rank[active(after)]
            actions.setdefault(k,tr)
            keys.add(k)
        all_rolls[roll] = actions
    if dump:
        count = len(rank)
        if os.path.getsize(dump) != 48*(count-1)**2:
            raise ValueError('dump length')
        with open(dump, 'rb') as file:
            table = {-1:raw(file, a,b,count)}
            for k in keys:
                table[k] = raw(file,b,k,count) if k else Q(-2 if len(y)==15 else -1)
    else:
        cmd = ['build/precise',str(n),'--query',str(a),str(b)]
        env = dict(os.environ)
        env.setdefault('OMP_NUM_THREADS','3')
        env.setdefault('OMP_WAIT_POLICY','PASSIVE')
        data = subprocess.check_output(cmd, text=True, env=env)
        table = {}
        for line in data.splitlines():
            k,*limbs = map(int,line.split())
            if k in table:
                raise ValueError('duplicate')
            table[k] = price(limbs)
        if table.keys() != keys | {-1}:
            raise ValueError('legal endpoints disagree')
        if 0 in keys and table[0] != (-2 if len(y)==15 else -1):
            raise ValueError('terminal score')
    chart = {roll:sorted([(-table[k],tr) for k,tr in actions.items()],reverse=True)
             for roll,actions in all_rolls.items()}
    v = sum((1+(d!=e))*chart[d,e][0][0] for d,e in ROLLS)/36
    if table[-1] != v:
        raise ValueError('root Bellman residual')
    return v,chart


def trace(t):
    return ' '.join(f'{k.source}/{k.target}({k.die})' for k in t)


if __name__=='__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('x',help='roller distances, comma separated')
    parser.add_argument('y',help='opposing distances from their own home')
    parser.add_argument('--dice', type=int, choices=range(1,7), nargs=2,
                        help='show all options for one roll instead of every optimal endpoint')
    parser.add_argument('--dump',help='read an optional precise N dump instead of solving')
    parser.add_argument('--n',type=int,help='checker limit of dump, default 15')
    args=parser.parse_args()
    v,chart=solve(parse(args.x),parse(args.y),args.dump,args.n)
    print('exact pre-roll equity',v,'points')
    print('decimal display',float(v))
    for (d,e), options in chart.items():
        if args.dice and [d,e] != sorted(args.dice):
            continue
        opt = options[0][0]
        for value,tr in options:
            if value == opt or args.dice:
                print(f'{d}-{e}', 'optimal' if value == opt else 'inferior',value,trace(tr))
