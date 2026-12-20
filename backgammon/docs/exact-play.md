# Exact checker play from interval certificates

These charts are **cubeless**. The first three use the indicated number of checkers from the beginning, so gammon and backgammon multipliers apply. The last uses ordinary fifteen-checker scoring from positions with at least twelve off per player. Every win there is a single. These are closed domains even after a hit. Once a checker is off it cannot be hit.

| Domain | Live boards | Ordered decisions | Unordered decisions requiring refinement | Rows sharpened | Extra bytes in XZ |
|---|---:|---:|---:|---:|---:|
| [One original](../benchmarks/check-lift-contact1.txt) | 601 | 21,636 | 0 | 0 | 32 |
| [Two original](../benchmarks/check-lift-contact2.txt) | 106,552 | 3,835,872 | 26,374 | 2,789 | 8,220 |
| [Three original, Hypergammon](../benchmarks/check-lift-contact3.txt) | 7,953,353 | 286,320,708 | 742,040 | 70,693 | 212,444 |
| [Last three of fifteen](../benchmarks/check-lift-single3.txt) | 7,953,353 | 286,320,708 | 522,944 | 63,559 | 209,548 |

Each chart certifies a deterministic optimal move for every board and ordered roll. Dice interchange preserves the legal trace set, as proved by Rules.swap_roll. In each row 21 unordered decisions cover all 36 ordered outcomes. The value of each board is given as a rigorous interval, with some exact entries. Once a policy is fixed, the exact rational value vector also has an implicit description as the unique solution of its linear equations. We have not inverted the three-checker system.

## The policy

For every legal trace compute the successor row in the opponent's perspective. Minimize the pair (original upper endpoint, row ID) lexicographically. Any trace reaching that row is optimal. End-of-game sentinels 0, 1 and 2 mean losses by the new roller. Their values are −1, −2 and −3 in the first three games and all −1 in the last chart. For the latter, pad to three slots when calculating a terminal ID, as if there were three original checkers, then score all three sentinels as singles. This retains the tie break of the verifier.

The Python [policy extractor](../src/policy.py) reads the verified table. The extra refinements only affect displayed values. For example, on opening 6-3 in cubeless Hypergammon it plays 23/17 and 22/19. This opening has checkers on 22, 23 and 24, so the recommendation does not apply to standard fifteen-checker openings.

## Why the test proves exact optimality

Write v for signed payoff in roller coordinates. For a successor set E and roll d, the mover maximizes −v(t) over t in E. Write F for the average of these maxima over all rolls. The original interval endpoints l,u satisfy

    l ≤ F(u),    F(l) ≤ u.

The verifier checks these inequalities again, including the three terminal entries. Alternating the sign and swapping endpoints at player-1 nodes converts them into ordinary monotone barriers in fixed-player signs. The stopping theorem gives l ≤ v ≤ u under every position's perspective. This also follows by applying the order-reversing map twice.

Replace a small set of intervals by points in their interiors or at their endpoints, obtaining a,b with l ≤ a ≤ b ≤ u. At every unchanged row, antitonicity gives

    a = l ≤ F(u) ≤ F(b),    F(a) ≤ F(l) ≤ u = b.

At each changed row verify that the chosen successor for each roll already has a point value in the new enclosure, the average is exactly the claimed point, and no alternative can do better. More generally, at **every** row and roll, let t be the chosen successor. For each distinct competitor z check

    b(t) ≤ a(z).

The comparison includes equality. When u(t) ≤ l(z) it is inherited immediately. Otherwise the verifier computes the refined comparison. Hence −v(t) is the maximum child payoff. At changed rows this also makes F(a)=F(b)=a=b. Thus the refined system is still a proof of enclosure. No induction down a graph of purported ties is needed. Each certified checker choice attains the true value, which proves security against arbitrary deviations by the stopping argument. This is stronger than merely picking a move with a small worst-case loss.

Forcing a point interval is optional. A strategic equality in a larger game might instead require a linear identity between continuations. Here point intervals sufficed. The [Lean lemmas](../DoubleSix/Sparse.lean) formalize the monotone and sign-reversing refinement rules and attainment from action comparisons. Native generation, the numerical scan and file decoding are outside that theorem chain.

## Arithmetic and independent replay

The [diagnostic scan](../src/ties.cpp) collected 80,263 distinct ambiguous pairs in Hypergammon. Only 186 involved contact. The [producer](../src/lift.cpp) follows competitive successors recursively until certified singleton rows or terminals. It attempts exact calculations on the grid of denominator 36^80 with shift +3, using checked unsigned 512-bit addition, subtraction and exact division. Unresolved cycles are left out. The producer discovered that every required pair on these four charts has equal value. The independent verification requires only the stated weak inequalities.

Let M=2^56 and D=36^10. The original bounds are stored as integers L,U divided by M. The additional file is a sorted list of decimal row IDs and nonnegative offsets z giving the exact signed point

    (L D + z) / (M D),     0 ≤ z ≤ (U−L)D.

[Conversion](../scripts/shrink_lift.py) uses Python integers and rejects inexact conversion. [Replay](../src/check_lift.cpp) uses an independent count-vector walker, the original table and these offsets. A row numerator for 36 outcomes has magnitude at most 108 M D, below 2^116. Original sums have magnitude at most 108 M, below 2^63. The maximum published width in integer steps is 123, so all offsets fit signed 64 bits. File sizes, row IDs, terminal values, containment, legal successors, all deviations and integer identities are checked. The checker does not read the producer's comparison list. Removing necessary refinements makes replay fail.

Run the following in the project directory. One chart needs about 0.3 GiB RAM for the final scan plus decompression overhead and under 0.2 GB raw disk.

    make verify-policy N=2
    make verify-policy N=3
    make verify-policy MODE=single N=3
    python3 src/policy.py contact 3 --opening --dice 6 3
    python3 src/policy.py single 3 1,4,bar 12,14,16 --dice 3 2

Use make produce-policy N=3 to derive and compare the extra records from the original bounds. Add MODE=single for the last-three chart. For fresh interval generation see [contact.md](contact.md).
