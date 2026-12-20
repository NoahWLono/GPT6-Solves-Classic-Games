"""Generate conditional award distributions for all eventual one-checker stakes.

Each row gives five winning weights and four losing weights. Future
optimality is an analytical statement proved separately. This code uses
a rational approximation only to select a candidate strategy pair.
"""
from fractions import Fraction as Q
import argparse
import json
import lzma
from math import lcm
from pathlib import Path
from post_rate import Kernel, M, POWERS


def generate(engine, x):
    policy, take, _, _ = engine.solve_at({j: x**j for j in POWERS})

    def column(power, loss):
        def money(stake):
            return [-Q(power == 2*stake), -Q(power == 3*stake),
                    Q(loss == 2*stake), Q(loss == 3*stake)]
        high = engine.evaluate(engine.keys, policy[2], [None]*(2*M), money(2))
        offers = [high[i] if take[i] else Q(power == 1) for i in range(M)] + [None]*M
        low = engine.evaluate(engine.keys, policy[1], offers, money(1))
        return [(1-2*p)*values[p*M+i] for values in (low, high) for p in range(2)
                for i in range(M)]

    cols = [column(j, 0) for j in POWERS] + [column(0, j) for j in (2, 3, 4, 6)]
    d = lcm(*(z.denominator for col in cols for z in col))
    rows = [[hex(int(d*z)) for z in row] for row in zip(*cols, strict=True)]
    return {'format': 'strips-v1', 'scale': hex(d), 'rows': rows}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('folder', type=Path)
    parser.add_argument('--root', type=Path, default=Path('certs/post1.rate.xz'))
    args = parser.parse_args()
    a, b, d = map(int, json.loads(lzma.decompress(args.root.read_bytes()))['bracket'])
    engine = Kernel()
    args.folder.mkdir(parents=True, exist_ok=True)
    for stake in (1, 2, 4, 8, 16, 32, 64):
        x = Q(round(Q(a+b, 2*d)**stake * 2**120), 2**120)
        data = generate(engine, x)
        tmp = args.folder / 'candidate'
        with lzma.open(tmp, 'wt', preset=3) as f:
            json.dump(data, f, separators=(',', ':'))
        size = tmp.stat().st_size
        tmp.replace(args.folder / f'{stake}.xz')
        print('stake', stake, 'bytes', size, 'scale bits', int(data['scale'], 16).bit_length(),
              flush=True)


if __name__ == '__main__':
    main()
