"""Certified numerical bounds on S(x,1), the standard match decay rate.

Use the checked geometric score plans, the universal post-Crawford edge,
and an entropy upper bound. Only integer and rational operations, including
the logarithm enclosures. This never calls the full-board price oracle.
"""
from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction as Q
from functools import lru_cache

from check_rates import read as read_first
from check_split import read as read_split


def up(a: int, b: int) -> int:
    return -((-a) // b)


@lru_cache(maxsize=1024)
def near(u: int, v: int, scale: int) -> tuple[int, int]:
    """Enclose scale*log(u/v) with 1 <= u/v <= 2."""
    if not (0 < v <= u <= 2*v and scale > 0):
        raise ValueError("expected 1 <= u/v <= 2 and positive scale")
    p, q = u-v, u+v
    # z = p/q. 0 <= z <= 1/3. Track scale*z^d, d odd.
    a, b = scale*p//q, up(scale*p, q)
    p2, q2 = p*p, q*q
    low = high = 0
    d = 1
    while b > 1:
        low += 2*a//d
        high += up(2*b, d)
        a, b = a*p2//q2, up(b*p2, q2)
        d += 2
    # Remaining terms total at most 2*z^d/(d*(1-z^2)).
    return low, high + up(9*b, 4*d)


def log_int(value: Q, scale: int) -> tuple[int, int]:
    """Enclose scale*log(value) at an arbitrary positive rational value."""
    if value <= 0 or scale < 1:
        raise ValueError("positive logarithm argument and scale required")
    if value < 1:
        left, right = log_int(1/value, scale)
        return -right, -left
    u, v = value.numerator, value.denominator
    k = u.bit_length() - v.bit_length()
    if u < v << k:
        k -= 1
    left, right = near(u, v << k, scale)
    a, b = near(2, 1, scale)
    return left + k*a, right + k*b


@lru_cache(maxsize=1)
def checked():
    return tuple(sorted(read_first().keys() | read_split().keys()))


@dataclass(frozen=True)
class Bound:
    x: Q
    lower: int
    upper: int
    digits: int
    witness: str

    def text(self) -> str:
        def fixed(j):
            whole, frac = divmod(j, 10**self.digits)
            return f"{whole}.{frac:0{self.digits}d}"
        return f"{self.x} {fixed(self.lower)} {fixed(self.upper)} {self.witness}"


def enclose(x: Q, digits: int = 20) -> Bound:
    """Rate per point needed by the opponent. Endpoints in units of 10^-digits."""
    if not isinstance(x, (int, Q)) or x < 0 or not 1 <= digits <= 300:
        raise ValueError("nonnegative rational ratio and 1..300 digits required")
    if x <= 1:
        return Bound(x, 0, 0, digits, "zero")
    n, m = x.numerator, x.denominator
    scale = 10**(digits + 14 + len(str(n)))
    block = (scale // 10**digits)*m

    def log(r):
        return log_int(r, scale)

    # Entropy upper bound with the unconditional critical-ratio lower bound 1.
    high = n*log(Q(2*n, n+m))[1] + m*log(Q(2*m, n+m))[1]
    # A universal lower bound also valid when the loss base is tiny.
    edge = (n*(log(Q(2))[0] + 6*log(Q(n, n+m))[0]) + 6*m*log(Q(m, n+m))[0])//6
    low, source = max((0, "zero"), (edge, "edge"))
    for a, b in checked():
        plan = n*log(Q(a+1, a))[0] + m*log(Q(b, b+1))[0]
        if plan > low:
            low, source = plan, f"{a}/{b}"
    if not 0 <= low <= high:
        raise ArithmeticError("inconsistent bounds")
    return Bound(x, low//block, up(high, block), digits, source)


def main():
    p = ArgumentParser(description=__doc__)
    p.add_argument("ratios", nargs="+", type=Q, help="e.g. 3/2 or 1.5")
    p.add_argument("--digits", type=int, default=20)
    args = p.parse_args()
    print("ratio lower upper source(a/b)")
    for x in args.ratios:
        print(enclose(x, args.digits).text())


if __name__ == "__main__":
    main()
