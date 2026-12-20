"""Cubeless endgame with four arbitrary terminal payments, in fixed coordinates."""
from argparse import ArgumentParser
from fractions import Fraction as Q
from lone import Chart, load, order, domain

FACETS = ((6, 13), (7, 17))


class Schedule:
    """Payments are to player zero, in order low win, high win, low loss, high loss."""
    def __init__(self):
        self.chart = Chart()
        self.high = load('lone-high')
        self.comparisons = [self.row(z, y) for z, y in FACETS]

    def row(self, z, y):
        return tuple(abs(t[25, z] - t[y, z])
                     for t in (self.chart.single, self.chart.ordinary, self.high))

    def margins(self, pay):
        a, b, c, d = map(Q, pay)
        p, q, bonus = (a-c)/2, (b-d)/2, (b+d-a-c)/2
        return tuple((3*p-2*q)*s + (q-p)*o - abs(bonus)*w for s, o, w in self.comparisons)

    def supports(self, pay):
        return min(self.margins(pay)) >= 0

    def peak(self):
        """Third and fourth extreme rays at P=1 and zero additive shift."""
        lines = [((3*s-o)/w, (o-2*s)/w) for s, o, w in self.comparisons]
        (x, y), (z, t) = lines
        q = (z-x)/(y-t)
        bonus = x+y*q
        return (1, q+bonus, -1, -q+bonus), (1, q-bonus, -1, -q-bonus)

    def distribution(self, x, y, turn=0):
        """Under the prescribed policy on both sides, irrespective of prizes."""
        if turn not in (0, 1) or not domain(x, y):
            raise ValueError('invalid board or player')
        s = self.chart.single[x, y]
        o = self.chart.ordinary[x, y]
        h = self.high[x, y]
        win_high = (h+o-2*s)/2
        loss_high = h-win_high
        out = ((1+s)/2 - win_high, win_high, (1-s)/2 - loss_high, loss_high)
        return out[2:]+out[:2] if turn else out

    def value(self, x, y, turn, pay):
        """Equilibrium payment to player zero, with either player on roll."""
        if not self.supports(pay):
            raise ValueError('this rule is not globally optimal for these payouts')
        return sum(q*Q(v) for q, v in zip(self.distribution(x, y, turn), pay, strict=True))

    def post(self, x, y, turn, pay, d, e):
        if not self.supports(pay) or turn not in (0, 1):
            raise ValueError('unsupported payouts or invalid turn')
        trace, z, w = order(x, y, d, e)
        amount = self.value(w, z, 1-turn, pay) if z else Q(pay[2*turn+(w >= 19)])
        return trace, z, w, amount


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument('x', type=int, help='roller distance')
    p.add_argument('y', type=int, help='opponent distance')
    p.add_argument('--turn', type=int, default=0, choices=(0, 1))
    p.add_argument('--pay', nargs=4, type=Q, default=(2, 3, -2, -3),
                   metavar=('WIN', 'HIGH_WIN', 'LOSS', 'HIGH_LOSS'))
    p.add_argument('--dice', nargs=2, type=int)
    args = p.parse_args()
    db = Schedule()
    try:
        if not db.supports(args.pay):
            bad = [k for k, v in zip(FACETS, db.margins(args.pay)) if v < 0]
            p.error(f'outside the global optimality region, failed comparisons {bad}')
        print('player zero equity', db.value(args.x, args.y, args.turn, args.pay))
        if args.dice:
            trace, z, w, post = db.post(args.x, args.y, args.turn, args.pay, *args.dice)
            print('die and source', trace, 'final distances', (z, w))
            print('player zero post-roll equity', post)
        else:
            print('fixed-rule probabilities for low win, high win, low loss, high loss')
            print(*db.distribution(args.x, args.y, args.turn))
    except ValueError as exc:
        p.error(str(exc))


if __name__ == '__main__':
    main()
