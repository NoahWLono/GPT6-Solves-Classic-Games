# Exact rational contact values on the 24-point board

Two complete **cubeless** domains use the same 106,552 live boards and different rewards. Each side is an unordered pair of distances from off, with 0 for a checker already off and 25 for the bar. The first domain has two original checkers with ordinary margins. In the second at least thirteen of the original fifteen per side are already off, so only single wins remain. The latter also gives signed win/loss equity for a decisive match game. For either domain use player-on-roll signs. Swap sides after every turn, including a dance.

| Quantity | Two original | Last two of fifteen |
|---|---:|---:|
| Independent audit | [Log](../benchmarks/check-system2.txt) | [Log](../benchmarks/check-system-single2.txt) |
| Live values | 106,552 | 106,552 |
| Distinct values including terminals | 100,933 | 99,054 |
| Ordered dice decisions | 3,835,872 | 3,835,872 |
| Decisions with a second distinct optimal endpoint | 99,343 | 168,274 |
| Largest cyclic block of the chosen policy | 52,864 | 53,174 |
| Feedback rows | 4,362 | 4,344 |
| Common denominator bits | 149,758 | 148,842 |
| Feedback certificate bytes | 81,697,183 | 80,860,458 |

For the optional symmetric two-original-checker opening with one on each of 23 and 24, the conditional equity for the higher roller is about +0.11332996728588342 points. Its reduced denominator has 149,713 bits. The ordinary pre-roll equity at that same board is about +0.15224391248377386. There is no fresh opening for the thirteen-off endgame. In the table test at 21,23 against 20,24 with 1-1, the resulting equity is approximately −0.0020554303689427626 points. The program exports the exact fractions in hexadecimal, since their decimal expansions are unsuitable for print.

## Independent verification

[check_system.py](../src/check_system.py) needs only candidate numbers and proposed successors. It does not import the solver. Given one ID for each of 21 rolls per board in a candidate policy, assign each terminal its exact negative margin, in units of a common positive denominator D. For every live row i, check

    36 N_i = − sum over d ≤ e of (2 − [d=e]) N_successor(i,d,e).

The feedback rows provide the starting numerators. Delete these rows and the terminals from the dependency graph, then topologically peel every remaining row. At each deletion the right side is known. Check exact divisibility by 36, absolute range and the resulting integer. Check every feedback equation last. Reject holes or leftover cycles. This determines the complete vector N with no rounding. Numerators can be sorted once. Pass only their exact ordinal ranks, identifying ties, to [check_order.cpp](../src/check_order.cpp).

That verifier regenerates all legal actions with the [count-vector implementation](../src/audit_turns.hpp), checks coverage against all pairs of sides and inspects **all 36 ordered throws** for every position. Each proposed ID must occur and minimize the opponent's rank amongst every legal endpoint. These checks turn the linear identities into the optimal Bellman equations. Under uniform [stopping](theory.md) they give the unique value and a pure optimal policy safe against all deviations. The earlier interval charts furnish deterministic proposals and serve as an additional comparison. Their accuracy is not an input assumption of the integer proof. The exact verifier is native code and Python, outside the Lean kernel.

## Producing candidates

1. Choose the [certified policy](exact-play.md) by the least pair of opponent upper endpoint and child ID. [structure.cpp](../src/structure.cpp) computes its strongly connected components. Without a hit, every nonempty turn strictly decreases combined pips. A hit leaves the next player on the bar. A dance exchanges the sides without decreasing pips. Include the targets of all backward edges in the order by total pips then ID. This breaks every cycle. The [feedback heuristic](../src/feedback.cpp) tries reinstating these vertices in ascending pip order. Reinstate one exactly when there is no path from it back to itself through already retained vertices. Finally verify that eliminating the other variables by substitution is possible. No minimum-size claim is needed.
2. The resulting sparse system has form A x = b over the rationals, with diagonal term 36 and positive weights for live successors. Every principal subsystem is invertible. Its live transition submatrix divided by 36, without the diagonal term and allowing all walks to be killed on leaving the subsystem, has powers tending to zero by uniform termination. Thus the negative of this transition submatrix has a convergent geometric inverse series for I plus the transition submatrix.
3. [lift_system.cpp](../src/lift_system.cpp) works modulo the prime p = 32,749. Express the acyclic variables in the homogeneous equations as combinations of free feedback variables. Substitute into the feedback rows to build the Schur complement and factor it once. Handle a changing right side by solving the triangular portion with zero feedback values, solving the residual system at the feedback vertices, then repeating substitution with those values. A singular modular system would require another prime. In both runs this prime worked.
4. Use Dixon-style lifting. Start with r₀=b. Solve A yᵢ = rᵢ modulo p using residues in [0,p), and set rᵢ₊₁ = (rᵢ − A yᵢ)/p. Check divisibility in every row. Consequently the first k digits encode a solution modulo pᵏ. Retain only feedback digits and three deterministic integer linear measurements, with nonnegative coefficients at most 127. Periodic checkpoints record the residual, projection carries and digit count.
5. For a projected residue R modulo Q=pᵏ, if the projected rational is a/d with |a| ≤ B d and B=3·127·106552, then R/Q lies within B/Q of some integer divided by d. [Reconstruction](../src/reconstruct.py) uses blocks of continued-fraction steps to propose d. Take the least common multiple of the candidates. The measurements can miss factors. The final check uses every board and is definitive. For each feedback variable, multiply its residue by D and center it modulo a power exceeding 6D to recover a signed numerator candidate. No randomness or probability of correctness enters verification.

Space is O(E+q²) machine words plus O(qk) modular digits for E edges, q feedback variables and k lifting steps. Work for this elementary implementation is O(Eq+q³+k(E+q²)) small modular operations plus reconstruction and audit. The checker stores one full numerator per board, about 2.2 GiB in the measured runs. The feedback format reduces the number stored persistently by more than a factor of 24. The roughly 650,000 roller-bar nodes of the largest three-checker component preclude the same dense approach without substantial new reduction.

## Reproduction

Run the following in the backgammon directory. They verify the published chunks. A complete rebuild from the policy needs a few hundred extra MB and several minutes per game. One OpenMP setup followed by single-core lifting suffices. Verification needs about 3 GiB RAM per game. No third-party integer library is needed.

```sh
make verify-system
make verify-system MODE=single
python3 src/exact_query.py contact --opening --export build/opening.txt
python3 src/exact_query.py single 21,23 20,24 --dice 1 1 --export build/point.txt
make rebuild-system
make rebuild-system MODE=single
# For a matching interrupted run
make rebuild-system RESUME=resume
```

The final two commands for a fresh build use 20,480 digits. The longer measured runs test additional precision. Do not change the mode or the order file when resuming. A query computes only the dependencies of the requested board and, for a roll, all its alternatives. Dependencies can still span much of the game. Verify a table before using this query interface. For immediate checker decisions without printing the rational, use the [policy reader](../src/policy.py).

## Format

The reassembled little-endian file has a four-byte DS2A marker, unsigned 32-bit row count q and byte width w, a positive w-byte unsigned D, then q strictly increasing unsigned 32-bit IDs and q corresponding signed w-byte two's-complement numerators. With distances 0 ≤ x ≤ y ≤ 25 the side rank is y(y+1)/2+x. Multiply the moving side rank by 351 and add the opponent's. Terminal IDs 0, 1 and 2 represent negative margins of 1, 2 and 3 respectively, all collapsed to −1 in the last-two domain. A policy record consists of the live row ID followed by 21 child IDs in lexicographic order of the unordered dice (smaller face first). Every field is an unsigned 32-bit integer. The two preexisting interval tables generate exactly the intended policy files. A malformed policy or an incorrect selection fails the independent replay.
