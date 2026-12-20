"""Check the local obstruction to all non-award periods, in chronological order.

No input files, numerical game values, nonlinear solver or floating point.
The short test uses six consecutive bits. The second skips the bit one
step behind and the bit six steps behind. Compare both orientations.
"""
from itertools import product

DELAYS = (1, 2, 3, 4, 6)
A = (0, 1, 2, 3, 4, 5)
B = (0, 2, 3, 4, 5, 7)


def clean(word, mask):
    """No two now-available masked windows at an award distance comparable."""
    n = len(word) - 1
    for d in DELAYS:
        if n < max(mask) + d:
            continue
        if not (any(word[n-j] > word[n-j-d] for j in mask)
                and any(word[n-j] < word[n-j-d] for j in mask)):
            return False
    return True


def survivors(masks, length):
    # Test each string from scratch. The Lean proof prunes bad prefixes.
    for word in product((0, 1), repeat=length):
        if all(clean(word[:n], mask) for n in range(7, length+1) for mask in masks):
            yield word


def word_periods():
    """Check which periods of a repeated word survive the first mask alone.

    Only distinct full windows are considered. Any minimal orbit with
    two identical windows would have failed to separate distinct points.
    Quotient by rotations but not complementation. A read-window length
    of six gives a maximum period of 20 by Sperner's theorem.
    """
    from collections import Counter

    def children(path):
        r = path[-1]
        for suffix in (2*r % 64, 2*r % 64 + 1):
            if suffix == path[0]:
                yield tuple(z % 2 for z in path)
            elif suffix > path[0] and all((suffix & z) not in (suffix, z) for z in path):
                yield from children(path + [suffix])

    short, both = Counter(), Counter()
    for seed in range(64):
        for word in children([seed]):
            p = len(word)
            short[p] += 1
            if all(any(word[(n-j) % p] > word[(n-d-j) % p] for j in B)
                   for n in range(p) for d in range(1, p)):
                both[p] += 1
    return dict(sorted(short.items())), dict(sorted(both.items()))


if __name__ == "__main__":
    print("chronological, newest last, tested 2^16 strings")
    a = list(survivors((A,), 16))
    b = list(survivors((A, B), 16))
    edge = list(survivors((A, B), 15))
    print("16 bits first mask", len(a), "both", len(b))
    print("15 bits both masks", len(edge), "first", ''.join(map(str, edge[0])))
    short, both = word_periods()
    print("periods and rotation classes at mask A", short)
    print("periods and rotation classes at both masks", both)
    if b or not a or not edge or tuple(both) != DELAYS:
        raise ValueError("unexpected obstruction")
