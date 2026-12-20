# Two checkers on four or eight points

These are separate, cubeless contact games. They demonstrate a complete chain from a legal-turn definition to certified optimal actions and rational values in cyclic play. No state identification with the 24-point game is assumed.

## Variants

Take four quadrants of length h, for h equal to 1 or 2. Each side starts on points 4h−1 and 4h measured in its own direction, with point 0 off and 4h+1 the bar. Positions are two ordered pairs, sorted within each pair, including checkers already off. Exclude interior overlaps in reflected coordinates and already completed games from the pre-roll database. Two independent fair dice have faces 1 and 2. Re-roll tied one-die opening throws. The high roller uses both results. On later turns use all four ordered outcomes uniformly. Doublets supply four moves. Enter from the bar first, hit blots, respect made points and bear off only when entirely in the home quadrant. Overshooting requires the farthest checker. Maximize dice used, breaking one-die ties by the higher face.

The **ordinary** payoff is ±1 for a single, ±2 if the loser has borne off none, ±3 if in addition the loser has a checker on the bar or in the winner's home. The **singles** payoff is ±1 regardless of margin. Win probability equals (1 + singles equity) / 2. All results use the pre-roll player's frame. After a roll the opponent's value is negated. Equality of the two starting sides makes unconditional pre-opening equity zero.

| Board | Live boards | Ordered rolls | Legal traces | Dances | Common denominator bits, ordinary and singles | Uniform expected turns bound |
|---|---:|---:|---:|---:|---:|---:|
| Four | 262 | 1,048 | 1,777 | 65 | 57 and 60 | 14 |
| Eight | 2,144 | 8,576 | 31,556 | 60 | 393 and 405 | 200 |

Given the winning opening throw, making point 2 on four points and point 6 on eight points is optimal under both payoffs. On four points the conditional equities are 448530899/698475375 and 298454531/1396950750. On eight points they are approximately 0.437971 and 0.203501. The exact fractions and next boards for both orders appear in [ReducedResult.lean](../DoubleSix/ReducedResult.lean).

## Independent paths

1. [Python generation](../src/reduced.py) takes reachable sets per dice order, proposes a policy using integer iterations, then uses [sparse integer elimination](../src/eliminate.py) on the chosen linear equations. Each elimination reduces pivot factors by their gcd and normalizes the new row. An elimination order based on counts of readers and columns controls fill. A failed comparison against any alternative rejects the policy. The iteration limit is a search budget. Correctness does not depend on convergence of the guesses.
2. [Independent replay](../src/check_reduced.py) enumerates all traces using checker counts, separately for each ordered roll. The text header holds h, faces and two positive denominators. Each row is four distances, one integer time bound and two signed numerators. Replay checks coverage, range, closure, all Bellman equations and a drift inequality. No proposed choices are trusted.
3. [Lean input](../scripts/reduced_fixture.py) packs the candidate numbers into natural numbers. [Reduced](../DoubleSix/Reduced.lean) enumerates all prefixes, filters by priority, checks closure, compares every action and decodes the shifted codes C = D(3 + equity). [ReducedSound](../DoubleSix/ReducedSound.lean) proves equivalence to the inductive prefix and maximal-turn definitions. [ReducedStrong](../DoubleSix/ReducedStrong.lean) connects the priority score to the two dice rules and proves step facts about hit, entry and bear-off. Every table row is checked by kernel reduction in [Reduced1](../DoubleSix/Reduced1.lean) and [Reduced2](../DoubleSix/Reduced2.lean). Nothing about Python, integer packing, or the elimination heuristic is assumed by these theorems. An erroneous serializer can only supply another candidate or fail.
4. [ReducedPlay](../DoubleSix/ReducedPlay.lean) defines finite mixed history trees with terminal payoff, active mass and expected truncated length. If w bounds 1 plus the mean of the largest child w for each roll (zero after finishing), induction gives n P(T > n) ≤ E[min(T,n)] ≤ w. This proves uniform almost-sure termination even when policies differ with the horizon. Each restricted matrix of live transition probabilities is transient by the same inequality, justifying principal elimination in exact arithmetic. [ReducedSecurity](../DoubleSix/ReducedSecurity.lean) uses the Bellman identities and a 3D times survival allowance to prove both security bounds. In the tree mode “some true” the roller follows an optimal action, in “some false” the other player does, and “none” is unrestricted. Mixing can use arbitrary real probabilities. An optimal tree is available for every horizon and the shifted value is the unique common limit. [ReducedResult](../DoubleSix/ReducedResult.lean) instantiates the full statement for both databases.

## Reproduction

From this directory run the following. The first two commands are fast. A clean kernel replay of the eight-point data is substantially more expensive. Keep the Lean build separate from other large memory jobs.

```sh
make reduced
make verify-reduced
LEAN_NUM_THREADS=1 lake build DoubleSix.ReducedResult
python3 src/check_reduced.py certs/reduced2.txt --query 7 8 7 8 1 2
```

See [four-point generation](../benchmarks/reduced-run1.txt), [eight-point generation](../benchmarks/reduced-run2.txt), [first audit](../benchmarks/reduced-check1.txt) and [second audit](../benchmarks/reduced-check2.txt).

The full kernel replays took [23.1 seconds](../benchmarks/replay-reduced1.txt) and [823 seconds](../benchmarks/replay-reduced2.txt) in the measured run. Allow at least 10 GiB for the latter, with one Lean worker. [Printed axiom dependencies](../benchmarks/reduced-result.txt) for the combined results are the usual propositional extensionality, classical choice and quotient soundness. The eight-point ordinary opening computation uses none.
