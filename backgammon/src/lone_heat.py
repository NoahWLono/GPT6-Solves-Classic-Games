"""Exact quadratic opening response for one active checker on the full board.

Certify by a separate program. The search here may use arbitrary guesses.
Money-optimal comparisons restrict the secondary problem. A fixed pair of
policies gives two rational moments by two 50-variable bar eliminations.
Only bar rows are exported.
"""
import argparse
from fractions import Fraction as Q
import json
import lzma
from pathlib import Path
from time import monotonic

from mini import M, Engine, compress, cut, idx, states
from verify import require


def matrix(graph, sides):
    """A pair of turns or a single symmetric turn, negative terminal leaves."""
    table = []
    for p in range(sides):
        rev = (sides - p - 1) * M
        end = sides * M + 2 * p
        for state in states:
            table.append([(w, tuple(rev+idx[t] if t[0] else end-t[1]-2 for t in opts))
                          for w, opts in graph[state]])
    return table


class Market:
    def __init__(self, last):
        self.engine = Engine(cap=1)
        self.last = last
        self.units = (1, 1) if last else (2, 3)
        self.graph = {n: matrix(self.engine.graph, n) for n in (1, 2)}
        self.primary = {}
        self.rules = {}

    def cash(self, depth, owners):
        """Stationary money policy, one or two opposing contexts at unit stake."""
        if (depth, owners[0]) in self.primary:
            return
        if depth:
            self.cash(depth-1, (-1, 1))
            double = [min(Q(1), 2*v) for v in self.primary[depth-1, -1]]
        else:
            double = [None]*M
        offers = sum(([None]*M if o < 0 else double for o in owners), [])
        ends = [-Q(i) for i in self.units]*len(owners)
        graph = self.graph[len(owners)]
        v = self.engine.solve(owners, graph, offers, ends) + ends
        for p, o in enumerate(owners):
            key = depth, o
            self.primary[key] = v[p*M:(p+1)*M]
            data = []
            for i in range(p*M, (p+1)*M):
                actions = []
                total = Q(0)
                for weight, choices in graph[i]:
                    price = min(v[j] for j in choices)
                    total -= weight*price
                    # Store the relative index, the two checker options at a tie
                    # survive even when the pre-roll decision is to offer.
                    best = tuple(j % M if j < len(owners)*M else M+(j-len(owners)*M)%2
                                 for j in choices if v[j] == price)
                    actions.append((weight, best))
                roll = total/36
                offer = offers[i]
                require(v[i] == (roll if offer is None else max(roll, offer)), (key, i))
                data.append((actions, v[i] == roll, v[i] == offer))
            self.rules[key] = data

    def proposal(self, k, sigma):
        rows = {}
        for i in range(k+1):
            owners = (0,) if i == k else (-1, 1)
            self.cash(i, owners)
            z = sigma / (1 << (k-i))
            for o in owners:
                self.moments(i, o, z, rows)
        def toss(p):
            u, v = rows[k, 0, 1-p]
            first, second = Q(0), Q(0)
            for w, options in self.rules[k, 0][idx[24, 24]][0]:
                if w != 2:
                    continue
                j = min(options, key=lambda t: v[t]-sigma*u[t])
                first -= u[j]
                second -= v[j]
            return first, second
        a, b = toss(0)
        c, d = toss(1)
        return (a-c)/30, (b-d)/30, rows

    def moments(self, i, owner, z, rows):
        """Two coupled roller roles. Signed moments flip at every turn."""
        keys = [(i, owner, 0), (i, -owner, 1)]
        offers, changes, ends = [[], []], [], [[], []]
        for p, (_, o, _) in enumerate(keys):
            sign = 1-2*p
            for r in (1, 2):
                ends[r-1].extend(-Q(sign*j**r) for j in self.units)
            for s, (_, _, offer) in enumerate(self.rules[i, o]):
                if not offer:
                    offers[0].append(None)
                    offers[1].append(None)
                    continue
                cash = 2*self.primary[i-1, -1][s]
                v, w = rows[i-1, -1, p]
                take = (2*v[s], 4*w[s])
                drop = (Q(sign), Q(sign))
                paid = min(((cash, take), (Q(1), drop)),
                           key=lambda item: (item[0], item[1][1]-z*item[1][0]))[1]
                for column, x in zip(offers, paid, strict=True):
                    column.append(x)
        # Choose from primary-optimal actions using secondary values.
        # Never rely on stabilisation. Every output is independently checked.
        policy = []
        for p, (_, o, _) in enumerate(keys):
            for s, (actions, roll, offer) in enumerate(self.rules[i, o]):
                def target(j):
                    return (1-p)*M+j if j < M else 2*M+2*p+(j-M)
                line = [(w, tuple(target(j) for j in opts)) for w, opts in actions]
                policy.append([(w, opts[0]) for w, opts in line] if roll else None)
                if (roll and offer) or (roll and any(len(opts)>1 for _, opts in line)):
                    changes.append((p*M+s, line, offer))
        for _ in range(12):
            vals = [self.engine.evaluate(keys, policy, c, m)+m
                    for c, m in zip(offers, ends, strict=True)]
            moves = 0
            for s, line, offer in changes:
                def excess(j):
                    return vals[1][j]-z*vals[0][j]
                chosen = [(w, min(opts, key=excess) if len(opts)>1 else opts[0])
                          for w, opts in line]
                if offer:
                    rolled = -sum(w*excess(j) for w, j in chosen)
                    if rolled < 36*(offers[1][s]-z*offers[0][s]):
                        chosen = None
                if chosen != policy[s]:
                    policy[s] = chosen
                    moves += 1
            if not moves:
                for p, key in enumerate(keys):
                    rows[key] = tuple(v[p*M:(p+1)*M] for v in vals)
                return
        raise ArithmeticError('secondary policy search did not settle')

    def solve(self, k):
        sigma = Q(2)
        for it in range(10):
            m, q, table = self.proposal(k, sigma)
            require(1 <= m <= 3*(1 << k) and q >= m, 'invalid moments')
            if q == sigma*m:
                break
            sigma = q/m
        else:
            raise ArithmeticError('no verified neutral candidate')
        pack = []
        for (i, o, p), (first, second) in sorted(table.items()):
            cols = [first, second]
            if p == 0:
                cols = [self.primary[i, o], *cols]
            pack.append([i, o, p, *[compress([v[j] for j in cut]) for v in cols]])
        return dict(last=self.last, k=k, summary=compress([sigma, m, q]), cuts=pack), (sigma, m, q, it+1)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('folder', type=Path)
    ap.add_argument('--max', type=int, default=6, dest='highest')
    ap.add_argument('--min', type=int, default=0, dest='lowest')
    ap.add_argument('--mode', choices=('last', 'original', 'both'), default='both')
    args = ap.parse_args()
    args.folder.mkdir(exist_ok=True, parents=True)
    start = monotonic()
    for last in (False, True):
        name = 'last' if last else 'original'
        if args.mode not in ('both', name):
            continue
        model = Market(last)
        for k in range(args.lowest, args.highest+1):
            data, (sigma, m, q, steps) = model.solve(k)
            path = args.folder/f'{name}-{k}.xz'
            tmp = path.with_suffix('.tmp')
            with lzma.open(tmp, 'wt', preset=2) as out:
                json.dump(data, out, separators=(',', ':'))
            tmp.replace(path)
            print(name, 1 << k, 'sigma', float(sigma), 'E', float(m), 'E2', float(q),
                  'bits', sigma.denominator.bit_length(), 'steps', steps, 'bytes', path.stat().st_size,
                  'elapsed', round(monotonic()-start, 2), flush=True)


if __name__ == '__main__':
    main()
