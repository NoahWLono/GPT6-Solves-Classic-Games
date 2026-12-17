"""Count raw (board, turn) pairs, grouped by material, without enumerating boards.

Counts include legally shaped arrangements with 1–12 pieces per side, not a claim that every
arrangement is reachable from the opening. No symmetry factor is applied.
"""
from collections import defaultdict
import sys

cap = int(sys.argv[1]) if len(sys.argv) == 2 else 6
if not 2 <= cap <= 24:
    raise SystemExit("specify a piece upper bound from 2 to 24")
counts = {(0, 0, 0, 0): 1}
for square in range(32):
    next_counts = defaultdict(int, counts)  # square empty
    for signature, ways in counts.items():
        if sum(signature) >= cap:
            continue
        for piece in range(4):
            if (piece == 0 and square >= 28) or (piece == 2 and square < 4):
                continue  # uncrowned man on its own destination row
            nxt = list(signature)
            nxt[piece] += 1
            if sum(nxt[:2]) > 12 or sum(nxt[2:]) > 12:
                continue
            next_counts[tuple(nxt)] += ways
    counts = next_counts
print("pieces,raw-state-count,number-of-slices,largest-slice,signature")
for pieces in range(2, cap + 1):
    slices = [
        (boards * 2, shape)
        for shape, boards in counts.items()
        if sum(shape) == pieces and sum(shape[:2]) > 0 and sum(shape[2:]) > 0
    ]
    high, signature = max(slices)
    print(pieces, sum(n for n, _ in slices), len(slices), high, signature, sep=",")
