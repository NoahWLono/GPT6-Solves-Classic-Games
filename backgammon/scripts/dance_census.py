"""Count every equal physical five-point bar board with 15 per side."""
from itertools import combinations_with_replacement
from math import comb
from collections import Counter
from hashlib import sha256

from dance import classify
from rules import side, consistent, singles


def census():
    # Five pairs and one bar checker consume eleven of the fifteen.
    hist = Counter()
    digest = sha256()
    for d in range(1, 7):
        core = [i for i in range(1, 7) if i != d for _ in range(2)] + [25]
        for extras in combinations_with_replacement(range(26), 4):
            s = side(*core, *(i for i in extras if i))
            board = (s, s)
            if not consistent(board):
                continue
            # No ambiguity between different choices of the missing point.
            if classify(board) != d:
                raise ValueError((s, d))
            options = [e for e in range(1, 7) if any(singles(board, e))]
            if options != [d]:
                raise ValueError((s, d, options))
            bridge = any(s[19:25])
            hist[d, s[0], bridge] += 1
            digest.update(bytes(s))
    print("die off static bridge")
    for d in range(1, 7):
        for off in range(5):
            pair = hist[d, off, True], hist[d, off, False]
            # Per die and fixed off count. Five extra piles plus the bar,
            # and the six complementary pairs (7,18),...,(12,13).
            # Coefficients of (1+x)^6/(1-x)^12. The last pair contributes
            # x/(1-x) on the bridge and (1+x) otherwise.
            k = 4 - off
            def coeff(power, n):
                return sum(comb(power, i)*comb(11+n-i, 11) for i in range(n+1))
            proof = sum(coeff(6, i) for i in range(k)), coeff(7, k)
            if proof != pair:
                raise ValueError((d, off, pair, proof))
            print(d, off, sum(pair), pair[0])
    print("total", hist.total(), "bridge", sum(n for (d, o, b), n in hist.items() if b))
    print("sha256", digest.hexdigest())


if __name__ == "__main__":
    census()
