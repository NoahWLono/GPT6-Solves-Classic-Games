# Cycles in the reduced-checker games

Use n=1,2,3 total checkers each, full board, ordinary cubeless points and no Jacoby. Losing with none off is a gammon, or backgammon if at least one loser remains on 19…25. These are **not** the last n checkers of an original 15, which would have different payoffs. The n=3 configuration is cubeless Hypergammon. The optional starting arrangement in the query tool puts one on each of points 25−n through 24. Opening equity conditional on winning the opening toss averages over the 15 unordered non-doubles, with no pre-roll double. Before the toss symmetry gives zero.

For one side sort distances ascending, including off zeros, and rank the sequence by Σ binomial(pᵢ+i−1,i), i=1…n. Adding i−1 changes a weakly increasing tuple to a strict combination, and colex rank counts all choices with smaller last entry first. Thus there are m=binomial(25+n,n) IDs, numbered from 0. The raw little-endian file stores two signed 64-bit integers L,U at byte offset 16(am+b) for roller a and opponent b. Ignore overlaps and exhausted sides (including internal terminal sentinels). Units are 2^−56 points. Files in Git are independent 32 MiB raw chunks compressed with XZ. See scripts/contact_files.py.

## Interval proof

For an endpoint c of a turn let c denote the successor **with players exchanged**, giving the new roller's equity. Terminal values are signed losses for the new roller. Define T V = −mean_d min_c V(c). The solver starts with [−3,3], applies T to opposite bounds, rounds outwards and intersects with previous bounds. Each sum has magnitude ≤108·2^56, within signed 64-bit arithmetic including rounding. The independent checker only requires

    L ≤ T U,   T L ≤ U,   −3 ≤ L ≤ U ≤ 3,

and terminal rewards, including all scoring distinctions. These are exact inequalities in integer units. Since T reverses order, use the **pair** of inequalities together. At every roll choose a legal successor minimizing U. Conditional on the state this guarantees at least L if the opponent's continuation is at most U. Against arbitrary opponent play, each successor gives the opponent at most U if the policy holder then secures L. Induct to a finite horizon with continuation bounds and remove the tail using [uniform stopping](theory.md). This proves both security guarantees even against randomized deviations. The interval width bounds policy loss at pre-roll nodes. At a post-roll node take the largest lower and largest upper endpoints after negation. Each is within the global width of the other. In particular cycles need no empirical convergence assumption. The stopping argument works with fewer than fifteen, since the additive bound only improves.

The solver stores a packed sparse graph, using the low 24 bits for the successor and the upper byte of each first word for list length. The independent verifier constructs count vectors, checks the combinatorial rank, scans all prefixes of both die orders, recomputes maximum use and higher-die precedence, calculates scores directly and checks both inequalities. A checkpoint is reusable with the same configuration via `build/contact N file iterations resume`. Only a successful final independent scan establishes the bounds. For broad certificates inspect the measured maximum width, not just the pass status.

## Exact one-checker renewal system

In this game one opponent checker can never block. A turn without a hit strictly lowers the sum of distances, including from the bar. After any nonterminal hit, the new roller starts on 25. Cut all such dependencies at the 25 states (25,j), j=1…25. For a candidate deterministic policy, work up in total pips, writing every value as an affine function of these 25 unknowns. Substitute their own rows and solve the resulting 25×25 rational system by elimination. Uniform stopping gives uniqueness for any fixed policy. This is a feedback vertex set reduction of a 601-state cyclic game. A candidate is extracted from the integer lower bounds. Only a successful independent Bellman test with **all** alternatives in the Python reference game accepts its exact values. The certificate is plain JSON triples (a,b,rational string). Recover optimal play by minimizing the opponent value after each roll. This argument does not generalize unchanged to blocked dances or multiple-bar positions.

## Ordinary endgame with three or fewer active

The `single` variant uses the identical graph on n=3 with all terminal payoffs ±1. Interpreting the three variable slots as the last three of fifteen and adding twelve off zeros to each side commutes with every checker step. No checker can come back from off. Blocking, entry, bearing-off and maximum-use tests are unchanged. Thus it covers a closed part of standard cubeless play and all such one-point match positions. Utility is signed equity. Convert to win probability by (1+equity)/2. On the overlap where both players have already borne off one of three, the ordinary three-original game must also agree. [All 106,552 of these interval pairs intersect](../benchmarks/overlap.txt).

```sh
make verify-single
python3 src/query.py single 3 build/single3.audit bar,5,5 21,23,23 --dice 3 2
```

For a full overlap check, run `PYTHONPATH=src python3 scripts/overlap.py --contact` after verifying both contact variants, both race sizes and building the full cubeless home matrix.
