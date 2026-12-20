"""Independent exact arithmetic for CashQuarterResult's cyclic four-state game."""
from fractions import Fraction as F

a, b, c, d = optimal = F(1, 28), F(1, 7), F(-1, 7), F(-2, 7)
p, r = F(1, 4), F(3, 4)


def branches(x):
    u, v, w, z = x
    offer, receive = (1, 2*(p+r*z)), (-1, 2*(-p+r*v))
    return (p+r*w, min(offer)), offer, (-p+r*u, max(receive)), receive


def turn(x):
    u, v, w, z = x
    own, _, other, _ = branches(x)
    return p+r*z, max(own), -p+r*v, min(other)


def passes(x):
    # Compare every pair at the two continuations in the designated player's signs.
    return min(x) > -4 and all(
        (a >= b or a < d) and (a <= b or b < c)
        for (a, b), (c, d) in zip(branches(optimal), branches(x))
    )


def simulate():
    assert turn(optimal) == optimal
    current = (F(-4),)*4
    for n in range(100):
        trial = turn(current)
        fee = F(1, 2**n)
        if passes(current):
            assert all(x + fee <= y for x, y in zip(current, trial))
            return n, current
        current = tuple(max(F(-4), x-fee) for x in trial)
    raise AssertionError("No success in the test window")


if __name__ == "__main__":
    n, x = simulate()
    assert n == 19
    assert x == (
        F(-4220112459, 137438953472), F(30138315189, 274877906944),
        F(-12085720967, 68719476736), F(-12085589895, 34359738368)
    )
    own, _, other, reply = branches(x)
    assert own[0] > own[1] and reply[0] < reply[1]
    assert branches(optimal)[2][0] > branches(optimal)[2][1]
    print("n", n, "fee", F(1, 2**n))
    print("side 0", *x)
    print("side 1", *(x[2:]+x[:2]))
    print("roll, take, enter reserve on opposing roll with", n+1,
          "slots, keep monitoring on opposing offer, pass at zero")
