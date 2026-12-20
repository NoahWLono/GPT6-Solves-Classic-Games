"""Read a verified one-checker neutral line at an exact rational scale."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from pathlib import Path

from check_lone_heat import Replay

ROOT = Path(__file__).resolve().parents[1]/'certs'/'heat'


def query(db, pos, actor, stake, owner, u, roll=None):
    """Return money, tilted roller price and optimal policies from a verified replay."""
    if not 0 < stake <= 1 << db.k or stake & (stake-1):
        raise ValueError('stake must be a power of two at or below the cap')
    if (stake == 1) != (owner == 'center') or owner not in ('center', 'roller', 'opponent'):
        raise ValueError('center at stake 1, owned at all larger stakes')
    if actor not in (0, 1) or not all(1 <= x <= 25 for x in pos) or sum(pos) == 25:
        raise ValueError('invalid actor or occupied point')
    if abs(u) > Q(1, 1 << db.bits):
        raise ValueError('scale outside certified interval')
    if roll is not None and not all(1 <= d <= 6 for d in roll):
        raise ValueError('invalid dice')
    key = (db.k-stake.bit_length()+1, dict(center=0, roller=1, opponent=-1)[owner],
           actor ^ int(u < 0))
    def amount(triple):
        a, b, c = triple
        return Q(a, db.unit)+abs(u)*(c-db.sigma*b)/db.unit
    decision = db.decision.get((key, pos), ('roll', 'unavailable'))
    record = {'offer': decision[0], 'response_if_offered': decision[1],
              'pre_roll': amount(db.table[key, pos])}
    if roll is not None:
        triple, (other, mine) = db.move(key, pos, roll)
        record.update(endpoint=(mine, other), after_roll=amount(triple))
    return record


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument('--cap', type=int, choices=[1 << k for k in range(7)], default=64)
    ap.add_argument('--last', action='store_true')
    ap.add_argument('--exact', action='store_true', help='also give ratios as hexadecimal integers')
    ap.add_argument('--board', type=int, nargs=2, metavar=('ROLLER', 'OTHER'), default=(6, 1))
    ap.add_argument('--actor', type=int, choices=(0, 1), default=0)
    ap.add_argument('--stake', type=int, default=1)
    ap.add_argument('--owner', choices=('roller', 'opponent', 'center'), default='center')
    ap.add_argument('--dice', type=int, nargs=2)
    ap.add_argument('--u', type=Q, default=Q(0))
    args = ap.parse_args()
    k = args.cap.bit_length()-1
    path = ROOT/(('last' if args.last else 'original')+f'-{k}.xz')
    db = Replay(path, k, args.last)
    db.verify()
    def show(label, x):
        if isinstance(x, Q):
            print(label, float(x))
            if args.exact:
                print('  ', hex(x.numerator), '/', hex(x.denominator))
        else:
            print(label, x)
    show('sigma', db.sigma)
    show('absolute u limit', Q(1, 1 << db.bits))
    try:
        data = query(db, tuple(args.board), args.actor, args.stake, args.owner, args.u,
                     tuple(args.dice) if args.dice else None)
    except ValueError as error:
        ap.error(str(error))
    print('values in roller coordinates')
    for label, x in data.items():
        show(label, x)


if __name__ == '__main__':
    main()
