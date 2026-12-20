"""Integer evaluation of DoubleSix/UniformNumbers.lean at any score.

The model is the ordinary fifteen-checker opening with a fresh Crawford
entitlement. The bounds compare negative log probability to its own rate.
No test prices or game values are estimated here.
"""
import argparse
from fractions import Fraction

PLACEMENTS = 18_528_583_971_150_433_019
HEIGHT = 2**66


def reserve(q: int) -> int:
    if q < 0:
        raise ValueError("non-negative resolution required")
    b = q + 1
    return 6 + 6 * HEIGHT * 4**q * (1 + 24*b + b*b)


def loss(n: int, q: int) -> Fraction:
    if n < 0:
        raise ValueError("non-negative distance required")
    return reserve(q) + Fraction(3*n, 2**q)


def minimum(n: int) -> tuple[int, Fraction]:
    """Exact minimum of the dyadic additive error over all integral q."""
    if n < 0:
        raise ValueError("non-negative distance required")
    # Forward differences increase strictly. By q=bit_length(n) the
    # rightmost term is < 3 and the next reserve increase exceeds 3.
    lo, hi = 0, n.bit_length()
    while lo < hi:
        mid = (lo + hi) // 2
        if (reserve(mid + 1) - reserve(mid)) << (mid + 1) >= 3*n:
            hi = mid
        else:
            lo = mid + 1
    return lo, loss(n, lo)


def comparison(n: int, k: int) -> Fraction:
    """Max rate error at cube cap 2**k, using also 0 <= S <= n."""
    if n < 0 or k < 1:
        raise ValueError("expected n >= 0, k >= 1")
    return Fraction(n, 2**max(0, k-67))


def cutoff(k: int) -> int:
    """Auxiliary height for the separate rational price algorithm."""
    if k < 1:
        raise ValueError("positive mesh denominator required")
    return (k * (6*(PLACEMENTS + 1) + 1)).bit_length()


def upper(x: Fraction, places: int = 18) -> str:
    if x < 0 or places < 1:
        raise ValueError("expected non-negative value and positive precision")
    unit = 10**places
    a, b = divmod(-(-x.numerator * unit // x.denominator), unit)
    return f"{a}.{b:0{places}d}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="+")
    parser.add_argument("--cap-exponent", type=int, default=96)
    args = parser.parse_args()
    for n in args.n:
        if n < 1 or args.cap_exponent < 1:
            parser.error("use strictly positive integers")
        q, bound = minimum(n)
        d = comparison(n, args.cap_exponent)
        print(f"n={n} q={q} error/n<={upper(bound/n)} "
              f"k={args.cap_exponent} (error+rate_gap)/n<={upper((bound+d)/n)}")


if __name__ == "__main__":
    main()
