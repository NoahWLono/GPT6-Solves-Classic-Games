# Standard late match play

Here both players have borne off at least one checker, so each win scores a single. Hits, re-entry and arbitrary contact are allowed. Match play has no cap preventing the necessary first offer. As in [the rules](rules.md), a player already at the target with one victory at the current stake may not offer. Use the signed payoff +1 for a match win and −1 for a loss. Convert to a probability by adding one and halving. Unless otherwise stated, signs below are those of the **roller**.

Let s be the signed value in a single decisive game with the same checkers. Use s = −1 in a child in which the previous roller has won. The formal statements use fixed-player signs instead, with player zero two away.

* At one-away all, or after a post-Crawford take with one side two away, the value is s. Neither player can offer. The rest of the game decides the match.
* At two-away versus one-away in the Crawford game, a win by the leader ends the match. A win by the trailer gives one-away all in a fresh symmetric opening with value zero. The trailer's value on roll is (s−1)/2 and the leader's is (s+1)/2. Every optimal checker choice transfers by positive affine scaling.
* At two-away versus one-away **after Crawford**, the trailer can always double before rolling. An offer is worth min(0,s). A pass leaves a tied match, a take makes the rest of this game decisive. Take when s ≤ 0 and pass when s ≥ 0, with either response allowed at equality.

The last claim holds for **any** live position of the standard fifteen with both sides off the gammon. In trailer signs the value before an offer is bounded above by zero, because the leader can pass every offer, and by the accepted value, because the leader can take every offer. In each comparison terminal rewards respect the claimed ordering, both players' checker optimizations preserve it, and a hit never brings back a checker already borne off. The formal proof establishes both inequalities by invariant preservation through iteration and takes the limit by the uniform stopping theorem. An offer attains the smaller upper bound. See [closure](../DoubleSix/Late.lean), [affine transport](../DoubleSix/Affine.lean), [always double](../DoubleSix/Post.lean) and [score formulas](../DoubleSix/Scores.lean). The fresh tied opening uses [player exchange](../DoubleSix/Exchange.lean).

## Before and after rolling

At center the leader must roll. For board i, let k(i,d) be the already certified successor that minimizes the next roller's s on ordered roll d. The leader's signed pre-roll value Z satisfies

    36 Z(i) = Σ_d max(0, −s(k(i,d)))
            = 36 s(i) + Σ_d max(0, s(k(i,d))).

The first equality follows from the trailer's offer and the monotonicity of clipping. The chosen move remains optimal, even if clipping creates additional ties. The second equality uses the cubeless equation. Hence max(0,s) ≤ Z ≤ (s+1)/2 by pointwise bounds on the positive part, and Z=s when all children have s ≤ 0.

The trailer is legally allowed to roll without doubling. After doing so the exact objective is to minimize the next leader's Z, assigning zero to an immediate single victory. Even weakly dominated turns have to be covered for a strong policy. The C++ checker enumerates all endpoints, choosing the smallest (upper bound on Z, ID). For overlapping intervals it collects the constant terms and coefficients of unknown s-values in each of the two expressions above. An identity between any two expansions proves equality without assumptions about dependencies among the unknowns. This step uses no float comparisons.

## Reproduction

    make verify-post
    python3 src/late_match.py crawford trailer 6,6 6,6 --dice 2 1
    python3 src/late_match.py post trailer 6,6 6,6 --declined --dice 2 1
    python3 src/late_match.py post leader 2,2,23 1,14,bar --dice 3 3

Run in the backgammon directory. The [reader](../src/late_match.py) accepts decisive, crawford, post or taken. With post trailer and dice it shows play conditional on a take, unless --declined specifies a roll without an offer. It uses the [single-win checker certificate](exact-play.md) for all 7,953,353 normalized boards with at most three still active on each side. The wider theorem for arbitrary counts is symbolic. Only the closed last-three portion has the complete numerical lookup. These charts stop upon winning the current game. A fresh tied match is valued by symmetry, with no numerical full-board checker strategy bundled for that continuation.

The [independent scan](../benchmarks/post-certified.txt) settled all 286,320,708 ordered trailer checker decisions in 275.0 CPU seconds and under 0.6 GiB. Among 3,324 unordered-roll overlaps there were 831 different pairs of successors. All were ties by affine cancellation. The signed pre-roll value conditional on declining to offer has width at most 91/2⁵⁶. There were 2,581,210 certified takes and 5,372,143 passes with the trailer on roll. The program counted 788,857 leader boards with point intervals. The count of exact zeros refers to s, not Z.

## Any trailer score

The new reduction needs **only the leader** to have borne off at least one checker. Let the trailer still need \(n\ge2\) points, let \(P_m\) be the [fresh post-Crawford opening probability](series.md#standard-fifteen-checker-theorems) for the trailer at \(m\)-away versus one-away with \(P_0=1\), and let \(w\) be the trailer's win probability under optimal win-only checker play from this board with the given roller. All entries below are **trailer match-winning probabilities**, including when the leader rolls.

| Situation | Exact value |
|---|---|
| Crawford, either roller | \(P_{n-1}w\) |
| Post-Crawford with an accepted two cube, either roller | \(P_{n-2}w\) |
| Post-Crawford with a centered cube, **trailer** on roll | \(\min(P_{n-1},P_{n-2}w)\) |

A leader win ends the match regardless of its multiplier. A trailer win is always a single at the current stake once the leader has a checker off. Those facts persist after every checker play. [Leader.lean](../DoubleSix/Leader.lean) proves the first two identities by positive affine transport. At the post-Crawford center the trailer may optimally offer immediately, with ties allowed. Passing gives the trailer \(P_{n-1}\), and accepting gives \(P_{n-2}w\), so the leader takes optimally when \(w\le P_{n-1}/P_{n-2}\) and passes optimally for the reverse inequality. The ratio belongs to \([1/2,1]\).

[PostOffer.lean](../DoubleSix/PostOffer.lean) also gives a rule even when the leader has **no** checkers off. Whenever accepting is an optimal response, an offer is an optimal action. Always accepting bounds the centered trailer price above by the two-cube price, since every trailer award can only improve with a larger stake. Offering attains that bound in this case. With a leader checker off, always passing gives a second upper bound of \(P_{n-1}\), so an offer attains the minimum in all cases. Without that condition a trailer may play on for a gammon. These formulas do not by themselves evaluate the probabilities \(P_m\) or \(w\) on arbitrary full-sized boards.

## Packed checker replay

A second [independent replay of the score reduction](../src/factor_post.cpp) works from the wide interval files. It shares the mandatory-prefix audit routine with the wide proof checker. First run `check_factor_wide` with **late and the matching correction proof** on the same two input files. These steps are both required.

For each possible leader move let the next signed value be in \([\ell_i,u_i]\) in units of \(2^{-56}\). Form the clipped interval
\[
 \left[\max(0,-\min_i u_i),\ \max(0,-\min_i \ell_i)\right].
\]
Sum over all 36 rolls. Intersect with the two bounds above, using \(Z=s\) if the minimum upper endpoint is nonpositive on every roll. Each resulting interval for \(36Z\) fits in a 64-bit lower field and 16-bit width. Only legal positions need storage. After computing this table, overwrite the working table with those columns and three zero terminal prices for the tied opening.

Now scan the same boards treating the roller as a trailer who declined to offer. Pick the least uncorrected upper endpoint of \(36Z\) with ties ordered by successor ID. If its interval meets another with the wrong strict order, generate that complete roll separately and record every competitor whose lower endpoint is below the chosen upper. For each such ordered pair reconstruct both exact affine representations of each price using the **refined** checker choice. Use refined disjoint bounds or an exact identity. The code also verifies every cube response. It fails if there is any undecided action.

```sh
make test-factor-post
python3 src/late_match.py post trailer 6,6 6,6 --packed build/fws2test --declined --dice 2 1
```

| Active checkers at most | Ordered decisions | Take | Pass | Comparisons requiring affine cancellation |
|---|---:|---:|---:|---:|
| [2](../benchmarks/post-wide2.txt) | 3,835,872 | 36,060 | 70,492 | 7 |
| [3](../benchmarks/post-wide3.txt) | 286,320,708 | 2,581,210 | 5,372,143 | 831 |

The 3-checker replay recovers the same responses as the earlier implementation. Its initial wider intervals lead to more comparisons. An [additional rational test](../scripts/late_match_test.py) computes 729 home-board pairs directly from a separate non-contact move graph and checks both kinds of checker decisions and the cube rule on each pair.

### Last four of fifteen

The [full post-Crawford scan](../benchmarks/post-wide4.txt) and the [underlying single-win proof](../benchmarks/policy-wide-late4.txt) now cover all 339,136,154 live roller-oriented boards with at most four active checkers on each side. This includes positions with hits and re-entry. At 2-away versus 1-away after Crawford, offer on every trailer turn. The checker verified 105,980,496 takes and 233,155,658 passes as optimal responses. The leader on roll is covered by the monotone clipping argument.

The off-path check covered 12,208,901,544 ordered checker decisions after the trailer declined. There were 4,045,995 unordered-roll overlaps and 847,199 distinct ordered pairs to compare, of which 30,172 used exact affine cancellation. No signs or pairs were left undecided. The leader's signed value has full width at most \(1143/(36\cdot2^{56})\). The trailer's signed value before the roll conditional on declining has width at most \(37592/(1296\cdot2^{56})\). Divide by two for probability widths. This check took 641.471 seconds at 14,907,960 KiB peak resident memory in addition to the underlying replay. A [separate exact regression](../benchmarks/late-match-test4.txt) used all 729 two-checker home pairs.

```sh
export OMP_NUM_THREADS=4 OMP_WAIT_POLICY=PASSIVE
make build/factor_fold
python3 scripts/fold_files.py unpack fws4
make post-late4
python3 src/late_match.py post trailer 4,8,18,25 3,9,13,22 --packed build/fws4full --declined --dice 5 3
PYTHONPATH=src python3 scripts/post_switch.py --packed build/fws4full
```

[Bar-entry example](../benchmarks/post-late4-example.txt). The trailer can cash for an exact 1/2 match chance. If instead the trailer rolls 5-3, enter with the three and play 8/3.

### A strict change of move

With both players in their home boards there are 43,681 live positions through four checkers each. Among 1,572,516 ordered decisions, **9,160** have disjoint sets of optimal endpoints between the decisive game and play by the trailer after declining. The [exact search](../scripts/post_switch.py) uses integer numerators over a power of 36 and checks each division. It works without any contact database. The optional packed-file comparison checks the following extremal example against the full strong policy. [Output](../benchmarks/post-switch4.txt).

The trailer has four on the 3-point, the leader has three on the 1-point and one on the 4-point, in their own coordinates. Roll double ones. These are all distinct results of the four moves.

| Trailer checkers after moving | Win if decisive | Win match if 2-away after declining |
|---|---:|---:|
| 2, 2, 2, 2 | 1115/5832 | **3/16** |
| 1, 2, 2, 3 | 1249/5832 | 1/6 |
| 1, 1, 3, 3 | 557/2916 | 1/6 |
| 2, 3, 3 | **1289/5832** | 1/6 |

Using the decisive play after declining costs \(1/48\) in match probability. The reverse error costs \(29/972\) in the decisive game. The example maximizes the smaller of the two regrets over the tested home-board domain, allowing the best possible choice among ties in each direction. It illustrates why solving only branches reached by one optimal strategy would miss genuine checker decisions.

```sh
PYTHONPATH=src python3 scripts/post_switch.py
```

### Proof for the specific move change

The theorem [Switch.switch](../DoubleSix/SwitchProof.lean) is in full fifteen-checker match coordinates. For **every** cube cap allowing a first double it proves optimality of both explicit legal traces above. Moreover, for every legal move, at least one of its two regrets is at least the corresponding displayed penalty. This rules out a shared optimum even allowing other trace orders and all ties.

The [generated subgraph](../DoubleSix/SwitchData.lean) contains 19 live checker lists and 144 live pairs. Its unit denominator is 11,664. [SwitchCheck](../DoubleSix/SwitchCheck.lean) checks in the kernel that each reported dice menu equals the set of reachable labels in both directions. It verifies closure on the relevant child pairs and both integer Bellman equations. [Thin](../DoubleSix/Thin.lean) strips zeros under the formal separated move relation. [HomeMenu](../DoubleSix/HomeMenu.lean) relates these labels back to actual legal turns and proves strict descent. [HomeRows](../DoubleSix/HomeRows.lean), [HomeReply](../DoubleSix/HomeReply.lean) and [HomeProof](../DoubleSix/HomeProof.lean) identify the resulting probabilities with the solved match equations by induction on the horizon. All remaining Crawford and post-Crawford scoring comes from the standard match definition.

```sh
make check-switch
```

This theorem uses the closed subgraph alone. The full search count, extremality over other starting boards, and the packed-grid comparison remain separate executable results.

## Kernel verification for all three-left home positions

The standard 15-checker position may have one, two or three active checkers per side, all within their own six points. That gives 83 live sides and 6,889 ordered pairs. The result concerns **two away against one away after Crawford**, with the first double enabled. It includes off-path moves. The paid value also gives the decisive and one-away-all values. The Crawford formula earlier on this page applies to the same boards.

Use roller match win probabilities. Let \(W(i,j)\) denote the probability after a take. Let \(H(i,j)\) be the leader's probability before rolling with the cube still centered. A move sends the roller's side from \(i\) to \(k\), leaving \(j\) unchanged. Set \(W(j,0)=0\) and, only for evaluating the trailer's omitted offer, \(H(j,0)=1/2\). The trailer wins a single on bearing off at center and must still win the tied match. A legal move has these three possible prices.

| On roll | Match probability |
|---|---|
| After a take, either player | \(1-W(j,k)\) |
| Leader at center | \(\max(1/2,1-W(j,k))\) |
| Trailer after rolling without an offer | \(1-H(j,k)\) |

Take the maximum over legal endpoints at each roll. Averaging the first and second maxima over the 36 rolls defines \(W,H\). At center before rolling the trailer may optimally offer for \(\min(1/2,W(i,j))\). The leader takes for \(W\le1/2\) and passes for \(W\ge1/2\). Terminal value conventions are implemented by explicit cases. The marked array row and column at index zero are never treated as prices.

[HomeAll](../DoubleSix/HomeAll.lean) defines a finite test including coverage of all lists of positive distances of length at most three, in arbitrary order. [HomeMoves](../DoubleSix/HomeMoves.lean) supplies the exact move formula for each legal trace and an equivalence between optimality and maximizing the integer price. [Home3Final.game](../DoubleSix/Home3Final.lean) applies the checked table to the full standard position. Starting from a legal 15-checker board, the proof deduces that both players have checkers off, erases all zeros, matches both sides up to permutation and transfers the result back. Each menu is checked in both directions against the rules. The packed prices share denominator 228,509,902,503,936. Verification uses 84 kernel reductions in six blocks and a separate coverage reduction.

The [numerical summary](../benchmarks/home3.txt) counts 6,474 strictly optimal offers and 415 ties. Replies split into 1,477 strict takes and 5,412 strict passes. Of 248,004 ordered checker decisions per phase, **107** have disjoint sets of optimal endpoints after a take and after an omitted offer. For an example, play 1-1 with (5,5,5) against (1,6,6). The decisive play leaves (2,4,5). The trailer after declining should leave (3,3,5). The minimum over all moves of the worse of the two losses is 6,793/839,808. Tallying strictness and extremizing this quantity are external integer computations. The script also compares the decisive values against the distinct six-checker certificate with a different scale and indexing.

~~~sh
LEAN_NUM_THREADS=1 make check-home3
PYTHONPATH=src python3 scripts/home3.py 5,5,5 1,6,6 --dice 1 1
~~~
