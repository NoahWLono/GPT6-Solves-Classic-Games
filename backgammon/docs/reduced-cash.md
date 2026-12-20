# A reachable doubling game without a saddle

The [four-point variant](reduced.md) has a legal state whose exact price **alternates forever** as the cap grows. In the unlimited game the two players' greatest guaranteed payoffs are \(1/7\) and \(-2/7\). [Lean checks this result](../DoubleSix/CornerResult.lean), including reachability and attainment. [Lean also proves](../DoubleSix/CornerLimit.lean) that the bounded games have saddles for every cap and their prices have no limit. This is a counterexample to inferring unrestricted solvability from almost-sure termination, even for checker games with ordinary cube ownership. The fifteen-checker game on 24 points still has an open uniqueness question.

## A short route to the gap

Use two checkers per player, four points, two fair two-sided dice, four moves on doubles, exact or legal oversize bearing off in the last quadrant, and the usual cube with no automatic doubles. Count from each player's own exit. Zero means off and 5 means on the bar. Each row below gives the **next roller first**. Start with both sides at (3,4). The unequal opening 1–2 is shown in the order used by the move routine.

| Turn | Dice | Cube before rolling | Next roller | Other |
|---:|---|---|---|---|
| 1 | 1–2 | Opening | (5,5) | (1,3) |
| 2 | 1–2 | Roll | (3,5) | (3,4) |
| 3 | 2–2 | Roll | (3,5) | (0,1) |
| 4 | 1–2 | Roll | (0,5) | (1,4) |
| 5 | 1–2 | Roll | (1,4) | (0,2) |
| 6 | 1–1 | Double and take | (0,5) | (0,1) |

On the last row the new roller owns the cube. Either ordinary or Jacoby play can produce this history. All awards below are per unit of the current stake. Both sides have already borne off one, so all wins are singles. Reachability is by legal play, with no optimality requirement on the path.

The following table omits the already borne-off men. Each nonterminal entry is again relative to the next roller. [CornerBoards](../DoubleSix/CornerBoards.lean) checks the path and compares the entire **ordered** menu against the reduced rules at each roll, including the four moves on doubles.

| Code | Roller, other | 1–1 | 1–2 or 2–1 | 2–2 |
|---|---|---|---|---|
| X | bar, 1 | X | Y or R | win |
| Y | bar, 2 | X | Y or D | win |
| R | 1, 2 | win | win | win |
| D | 2, 2 | win | win | D |

In D, 2–2 cannot move since the checker is outside the home quadrant. Every state terminates within one turn with probability at least \(1/4\) for **all** policies. Yet any number of repeated takes is possible.

## Exact prices

A means that the opponent owns the cube, B that the roller owns it. At a fixed remaining cap k write \(A_k,B_k\) for the two roller prices on X and Y. One unit of k means **one more permitted take**, so a take doubles the stake, switches the right to A for the compulsory roll and reduces k by one. No rolls are consumed by the offer or response.

| Board | k | A | B |
|---|---|---:|---:|
| X, Y | even, including zero | 1/7 | 1/7 |
| X, Y | odd | 1/28 | 2/7 |
| R | any | 1 | 1 |
| D | zero | 3/5 | 3/5 |
| D | positive | 1/2 | 1 |

In both X and Y hitting is optimal for unequal rolls. Substitution gives
\[
  A_k=(1-3B_k)/4,\qquad
  B_{k+1}=\max\{(1-3A_{k+1})/4,\ \min(1,2A_k)\}.
\]
At zero the option is absent. [CornerParity](../DoubleSix/CornerParity.lean) checks every decision in both signs. [CornerCap](../DoubleSix/CornerCap.lean) bounds the absolute award by \(3\cdot2^k\), so all policy pairs are integrable. Each side optimizes against the signed table and is guaranteed its price even at a partial turn. The subsequences of the roller-owned price are distinct constants.

For the unrestricted cube use [security against arbitrary opponents](attainment.md). Write L for the maximum the roller can guarantee and U for minus the maximum the other player can guarantee. At X and Y the intervals are
\[
    [L_A,U_A]=[1/28,1/7],\qquad [L_B,U_B]=[1/7,2/7].
\]
The upper and lower endpoint on the **same** right must be paired with the opposite endpoint on the following turn. For instance the roller's lower A price is \((1-3U_B)/4\). There is no common value at these states. The statement concerns ordinary expectation against all unilateral deviations, with each guaranteeing policy safe against all opponents. No payoff is assigned to a play distribution of undefined expectation.

The [direct comparison](../DoubleSix/CornerLeast.lean) bounds every real fixed point using the minimum of the clipped bar prices. [CornerResult](../DoubleSix/CornerResult.lean) identifies the least point for each player and proves optimality of the executable policy by [certified elimination](pivot.md). The [two runs](../benchmarks/corner-lean.txt) needed 16 charged sweeps on 16 labelled states, receiving no table of prices as program input. The closure includes both roller identities, both owned rights and all four boards. This proof is independent of the large text tables.

## All boards and all rights

The independent programs also analyze the full four- and eight-point variants with the ordinary and Jacoby centers. Centered Jacoby pays singles on a win until a take. Both versions then use ordinary owned prices. Counts below pool both centers with the two shared owned rights. The board is in roller coordinates, with each player label allowed as roller.

| Points | Live boards | Legal traces on four ordered rolls | Contexts | Signed fields | Positive gaps | Reachable contexts | Reachable gaps |
|---|---:|---:|---:|---:|---:|---:|---:|
| 4 | 262 | 1,777 | 1,048 | 2,096 | 77 | 428 | 12 |
| 8 | 2,144 | 31,556 | 8,576 | 17,152 | 0 | 5,316 | 0 |

The first row has 21 gaps for A, 19 for B, 19 for ordinary center and 18 for Jacoby center. Three in each category are reachable from the corresponding start. The earliest is after five turns. The maximum width is 3/14, attained for example at X with either center. At both openings, the exact price before deciding the starter is zero. Given the winning throw, the Jacoby values are 131/180 and 29/64, respectively. Full fractions, including the larger ordinary prices, appear in the [four-point](../benchmarks/reduced-cash-check1.txt) and [eight-point](../benchmarks/reduced-cash-check2.txt) audits.

These all-board totals are **integer replay results**, separate from the kernel proof for the four-board closure. The [generator](../src/reduced_cash.py) uses sorted pairs, three dice classes, powers of four for charged sweeps and sparse integer elimination on proposed joint policies. Early proposals actually failed range, Bellman or separation tests. The first scheduled successes came at n=64 and n=128 with common denominators of 76 and 853 bits.

The [verifier](../src/check_reduced_cash.py) uses checker counts, all four ordered rolls and all traces. A `DSRC1 h n D` header gives quadrant size, sweep count and positive denominator. Each row has four checker coordinates, positive integer W, and eight signed numerators over D. The first four are from the designated player's perspective when rolling, then four with that player waiting. Order is A, B, ordinary center, Jacoby center. Negating the second group gives upper prices in roller signs.

* Check the board set, turn legality by separate regeneration, and \(4+\sum_d\max W_{\rm child}\le4W\) with terminal weight zero. For \(M=\max W\), the chance of survival after n turns is at most \(W_0(1-1/M)^n\). Here M is 14 and 200 respectively.
* At each sign check all equations, the box, the charged lower inequality and every strict [separation test](sweep.md) at checker, offer and reply choices. For a menu, checking every ordered pair implies the binary-tree tests for any bracketing. The alternative with the higher exact maximum includes a maximizing leaf that strictly dominates all leaves in the lower menu. The minimization at the reply has only two branches.
* In opposite roller signs the lower iteration becomes the upper iteration with **added** charge, starting at +4. A take is twice the compulsory A price. Sign reversal and swapping the labels regenerate the other player's program.
* Follow all legal nonterminal edges by breadth-first search, allowing offers on ordinary turns only where the cube right permits. Passing is terminal. Keep each center distinct.

## Reproduction and policy lookup

```sh
make reduced-cash verify-reduced-cash
LEAN_NUM_THREADS=1 lake build DoubleSix.CornerRun DoubleSix.CornerLimit
python3 src/check_reduced_cash.py certs/reduced-cash1.txt --query 0 5 0 1 --right roller
python3 src/check_reduced_cash.py certs/reduced-cash1.txt --query 0 5 0 1 --right opponent --dice 1 2
```

[Combined replay log](../benchmarks/reduced-cash-replay.txt). The largest Python generation used about 51 MiB. The [tests](../tests/test_reduced_cash.py) include altered certificates, monitoring, reserve actions and the six-turn depth.

The query checks the whole table first. Options are zero-indexed. Each checker path gives (source, destination, die) in the current roller's coordinates. Supply the current cube right, including `opponent` after accepting a double. The reported lower and upper prices use the full equilibrium continuation for the corresponding sign. `pick` uses the actor's actual security policy. The roller uses the lower guard for offers and checker play. The responder uses the upper guard for replies. An opening query uses the observed unequal dice and the selected center, with the cube decision omitted.

Each player has **separate** memory. Start with no `--reserve`. If an observed opponent selects an index in `switch_if_monitoring`, switch permanently to `--reserve n+1` (65 or 129) for the remainder of that turn. Decrement once after each completed turn, stopping at zero. With positive reserve m use continuation \(F^{m-1}(-4)\) in the actor's signs. At zero choose the first option, meaning no offer, pass, or the first legal checker play. Switching is only for a player still monitoring. In particular a response and the roll after a take belong to the same turn.
