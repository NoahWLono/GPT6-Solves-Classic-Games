"""Exact local elimination for equal five-point closures with both on the bar.

Inputs are conditional means for the 11 ordered rolls which enter, as signed
prices from the roller's perspective per unit stake. No opponent model or
rollout is used. Calling with guessed means gives only conditional results.
"""
from argparse import ArgumentParser
from fractions import Fraction as Q
from typing import NamedTuple

from rules import consistent


class Pair(NamedTuple):
    low: Q
    high: Q

    def __str__(self):
        return f"[{self.low}, {self.high}]"


class Prices(NamedTuple):
    yours: Pair
    theirs: Pair
    center: Pair


def classify(board):
    """Return the unique entry die on this domain, or None."""
    if not consistent(board):
        raise ValueError("inconsistent standard board")
    a, b = board
    if a != b or not a[25]:
        return None
    free = [d for d in range(1, 7) if a[d] < 2]
    return free[0] if len(free) == 1 else None


def _valid(q):
    if type(q) not in (int, Q) or not -3 <= q <= 3:
        raise ValueError("need an exact price in [-3,3]")
    return Q(q)


def _pair(x):
    a, b = map(_valid, x)
    if a > b:
        raise ValueError("unordered prices")
    return Pair(a, b)


def _after(a, b):
    return (11*a-25*b)/36


def _rest(a, b):
    return (36*a-25*b)/61


def _reply(x):
    return min(Q(1), 2*x)


def _middle(c, d, u, w):
    return max(u, min(_rest(c, d), _after(c, w)))


def solve(m, n, c):
    """Exact extremal output given exact extremal exits, ordered low, high.

    m = opponent-owned, n = roller-owned, c = centered.
    Reject reversed or out-of-box inputs. The caller supplies the evidence
    that the numbers actually are the exit prices. The algebraic formula
    also gives outer bounds if the inputs enclose all three exit pairs.
    """
    a, b = _pair(m)
    y, z = _pair(n)
    p, q = _pair(c)
    lo = _rest(y, b)
    ah = _rest(b, y)
    hi = max(_rest(z, a), _reply(ah))
    al = _after(a, hi)
    ul, uh = _reply(al), _reply(ah)
    return Prices(_pair((lo, hi)), _pair((al, ah)),
                  _pair((_middle(p, q, ul, uh), _middle(q, p, uh, ul))))


def main():
    parser = ArgumentParser(description=__doc__)
    for name in ("theirs", "yours", "center"):
        parser.add_argument(name, type=Q, nargs=2, metavar="PRICE")
    args = parser.parse_args()
    result = solve(args.theirs, args.yours, args.center)
    for field, pair in result._asdict().items():
        print(f"{field} {pair} width {pair.high-pair.low}")
    print("conditional lower roll minus offer", result.yours.low - _reply(result.theirs.low))


if __name__ == "__main__":
    main()
