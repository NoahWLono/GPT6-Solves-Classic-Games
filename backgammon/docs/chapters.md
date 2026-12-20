# Exact decisions at bounded stakes and match scores

A layer represents one pair of current scores and one cube situation, in up to two orientations. Its checkers move on the full 24-point board. Every roll, including a dance, reverses orientation. A take moves to another layer before the same player rolls. A pass or bear-off either settles the contest or starts another game with a fresh opening throw.

## Verified domains

| Two checkers per side | Contexts | Distinct tables | Values with context | Full-width bound in units of 2⁻⁵⁶ | Replay |
|---|---:|---:|---:|---:|---|
| Two **original**, all matches through five | 104 | 73 | 11,081,408 | 127 | [Log](../benchmarks/sharp-ch2match.txt) |
| Two **original**, all matches through eleven | 710 | 573 | 75,651,920 | 132 | [Log](../benchmarks/sharp-ch2eleven.txt) |
| Two original, cube through 64, ordinary and Jacoby | 26 | 13 | 2,770,352 | 236 | [Log](../benchmarks/sharp-ch2money.txt) |
| Last two of fifteen, cube through 64, both modes | 26 | 12 | 2,770,352 | 158 | [Log](../benchmarks/sharp-ch2late.txt) |

Each field covers 106,552 legal live roller-relative positions. The two-original-checker variant starts each fresh game with one man on 23 and one on 24 per player. Singles, gammons and backgammons apply. For **last two**, at least thirteen of each side's standard fifteen are already off. No fresh opening is asserted for this domain and every win is a single. Money values use points per current stake. Match values in the files use signed win/loss utility and the probability interval is half as wide.

There is a deterministic exactly optimal action for each checker decision and every legal cube and response decision in these tables. This includes a roll without offering in a position where offering is optimal. Values are rigorous intervals, with an implicit exact description by the unique equations of the certified policy. The independent replay is native software. The numerical data have not been replayed in Lean.

## How to reproduce and use

Run in the backgammon repository directory. Regular verification unpacks the published blocks, compares every SHA-256 digest, reconstructs the game and tests every decision. The archive need never be trusted to contain a computed policy.

```
make verify-chapters CHART=ch2match
make verify-chapters CHART=ch2money
make verify-chapters CHART=ch2late
python3 src/score_query.py build/ch2match --away 3 1 --post --opening --dice 6 3
python3 src/score_query.py build/ch2match 6 6 --away 2 1 --post --dice 4 1
python3 src/score_query.py build/ch2money 6,6 6,6 --dice 2 1
python3 src/score_query.py build/ch2late 7,12 4,15 --cube 4 --owner self --dice 6 6
```

The first example gives about 0.439938521213 before the toss for the side three away in a post-Crawford two-original-checker match. Both orientations of the unequal opening dice are used. The [query tool](../src/score_query.py) reports exact endpoints and a display approximation. Options use each player's own coordinates. A missing checker is off. `--owner` is relative to the roller and `--jacoby` selects the optional money rule. At a live cube the two printed dice continuations answer different conditional questions. The action after declining to offer need not be optimal after a take.

```
OMP_NUM_THREADS=1 make rebuild-chapters N=2 CHART=ch2match CHAPTER_MODE=match LIMIT=5
OMP_NUM_THREADS=1 make rebuild-chapters N=2 CHART=ch2money CHAPTER_MODE=money LIMIT=64
OMP_NUM_THREADS=1 make rebuild-chapters N=2 CHART=ch2late CHAPTER_MODE=late LIMIT=64
make test-chapters
```

The larger eleven-point chart is distributed by [plan and SHA-256 commitments](../certs/ch2eleven) with an [opening probability table](../certs/ch2eleven/openings.csv). Rebuild its 1.13 GB of raw values and run the exact replay as follows.

```
OMP_NUM_THREADS=1 make rebuild-chapters N=2 CHART=ch2eleven CHAPTER_MODE=match LIMIT=11
python3 scripts/match_table.py build/ch2eleven | cmp - certs/ch2eleven/openings.csv
python3 src/score_query.py build/ch2eleven --away 11 9 --opening --dice 6 3
```

At eleven away versus nine, the pre-toss match-winning probability in this variant is [about 41.7866%](../benchmarks/query-eleven.txt). Conditional on starting with 6–3, a maximizing trace is 24/18 18/15, with match-winning probability about 42.9511%. The native [replay](../benchmarks/sharp-ch2eleven.txt) covers 2,723,469,120 ordered checker decisions before equation sharing. It proved 131,983,546 identities and used the offer comparison 236,668 times. [Generation](../benchmarks/ch2eleven.txt) took about 316 seconds, replay 48 seconds. The [Lean comparison](../DoubleSix/Dead.lean) is a mathematical result for the full game under stated hypotheses. Its application here is implemented independently in the native verifier for the reduced game.

To compute another finite chart, replace the directory and parameters below. A successful bounds-only replay verifies the intervals. A successful `exact` replay is required for the exact policy claim.

```
python3 src/chapters.py 2 match 5 build/example/plan
OMP_NUM_THREADS=1 build/chapters build/example stop=4
OMP_NUM_THREADS=1 build/chapters build/example resume
build/check_chapters build/example
build/check_chapters build/example exact
```

A successful pair is checkpointed only after all its tables have been renamed. A fresh run invalidates old suffix files. A resume checks the plan, version and cursor, reads completed pairs and recomputes earlier opening values. This is a recovery mechanism. The final replay checks the content. The [test](../scripts/chapter_test.py) includes stale suffixes, changed plans, an invalid reward, a false Bellman value, thread-count independence, a forced dance and Crawford cases. The [one-checker cross-check](../benchmarks/chapter-oracle.txt) compares 78,130 enclosures against exact fractions from the [separate renewal computation](cube.md). For exact one-checker match decisions use that earlier certificate.

## Layer semantics and aliases

The [compiler](../src/chapters.py) lists tuples (a,b,u,c,o) with the roller and opponent distances to match victory, Crawford-used flag, cube value and owner. Owner −1 means the opponent, 0 center, +1 the roller. For money a=b=0 and u selects Jacoby. Start with every positive score pair through the limit at center. When one player is one away include both Crawford and already-used labels. Close under role reversal and every allowed take. These are all rights and levels obtainable from the centered game at those scores under the stated [offer rule](rules.md), irrespective of checker reachability. There is no offer on the opening throw.

A line of a plan records table number, opposite orientation, awards for single, gammon and backgammon, and the offered-and-taken table or zero. Award code −k means the constant +k, zero is a fresh equal-score tie, and a positive integer indexes the earlier signed opening. A pass pays the single award at the old stake. A take doubles normalized money values, but directly uses the new match layer without another factor. The opponent now owns the cube. Groups are ordered by smaller away sums first and by larger stake first at a given score. Two groups can share tables when both orientations have identical equations, including their references to preceding groups. [The plan checker](../src/score_rules.hpp) reconstructs the required set from scratch, verifies the entire mapping, checks every formula, checks the orientation involution and prevents circular references between groups. No assumption about the actual equality of different estimated match equities is used to alias groups.

For one orientation i write j for its opposite, y for a live board in roller coordinates and E(y,d) for the endpoints under dice d. Each endpoint switches sides and role, including the empty trace. Terminal endpoints 0, 1, 2 in the j table denote the **negative** of i's three awards. With r equal to 1 for matches and 2 for money,

    R_i(y) = (1/36) sum_d max_{z in E(y,d)} −V_j(z)
    D_i(y) = min(pass_i, r V_take(i)(y))
    V_i(y) = max(R_i(y),D_i(y)) when eligible and R_i(y) otherwise.

At the opening use the legal maxima for each of the fifteen unordered distinct pairs on the start board. Sum them for i, subtract the analogous fifteen for j, then divide by 30. This accounts for the two possible winners and rerolls. Identical orientations cancel exactly. Tied future scores likewise have value zero by player exchange. In the prescribed deterministic policy all table selections are relative to the roller, so the same cancellations hold for its fixed-profile value.

## Two different enclosures from one scan

A row stores signed 64-bit lower and upper endpoints in units of 2⁻⁵⁶. Files `v1`, `v2`, etc. are little endian. The row address is 16(a m+b) with the [side ranks](contact.md) a,b and side count m. Invalid rows are unused. The verifier computes L_R by negating successor upper endpoints and maximizing at each roll. It computes U_R by negating lower endpoints. Compute L_D and U_D by corresponding minima. Check L ≤ max(L_R,L_D) and max(U_R,U_D) ≤ U, omitting a forbidden D. Also check bounds, slot coverage, orientation, independent legal turns and awards. Unrounded roll sums are compared with 36 times the endpoints. In fixed-player signs these are lower and upper barriers. The uniform stopping theorem gives enclosure for the true optimum. Openings and accepted awards are justified in dependency order.

For the fixed profile use these precise conventions, also implemented in the reader.

1. Minimize (successor upper endpoint, successor ID) at every checker decision.
2. When responding, minimize (upper, lower) in the offerer's signs, taking on a complete tie.
3. Maximize (lower, upper) between rolling and offering, rolling on a complete tie, with one match exception. Offer when U_D > L_R and L_D ≥ L. In all cases explicitly check that the chosen option's lower bound is at least the stored lower bound.

Choice 1 attains L_R and costs at most U_R. Choice 2 attains U_D and yields at least L_D. Choice 3 plus the upper barrier now gives an enclosure for the **fixed profile** as well. For example, an approximate maximizing action alone would not justify substituting a policy value in place of the optimum. The separate barrier argument avoids this circular inference. A prescribed action is already optimal against the profile if its interval weakly separates from all alternative intervals. Overlaps require additional proof.

## Comparison of an offer with delaying

This test uses true game values. Orient payoffs toward the prospective doubler. Suppose the opponent cannot offer at the old level, there are no further offers at the taken level, and all possible terminal checker awards weakly favor the doubler at the taken level compared with the old one. File-dependent comparisons of awards require identical references or separated enclosures. Then the value of the accepted game A is an **upper barrier** on the old level. With A as continuation, rolling yields at most A since checker actions and dice are identical and the terminal awards satisfy the comparison. Offering yields min(pass,A), also at most A. The opponent can only roll. Uniform termination implies the desired comparison even with contact cycles.

If A ≤ pass, offering attains that upper bound. The verifier also allows a separate bound by pass when the opponent already has a checker off, so the doubler can win only a single, and every loss ends the match. Rolling and offering then preserve the upper bound by pass. In this case the smaller of the two barriers is attained by offering. Both tests require that the actual policy chooses the offer.

One may therefore temporarily force these proved-optimal offers. The original optimal vector still satisfies the modified equations and is their unique solution. The fixed profile is unchanged. The remaining checker choices, including those conditional on an omitted pre-roll option, and every response still undergo the deviation test below. Once this test succeeds, restoring the options cannot improve on the proved-optimal actions.

## Closing the other overlaps

The [algebra checker](../src/score_proof.hpp) expands the value of the fixed policy at both children. It substitutes only finite identities, using exact arithmetic with a scale 2⁵⁶ · 36¹² for affine forms in 1 and previous fresh values. A singleton enclosure is a known rational. A response substitutes pass or the accepted table at its appropriate factor. A roll substitutes the negative average of the selected successors. Reversed opening labels have opposite coefficients. Success requires identical coefficients. Products, sums and exact divisions are checked. The 128-bit working range can limit the proof search, never justify dropping a term.

When this reduction alone encounters a cycle, subtract the two expressions and expand **at equal numbers of rolls**. A take changes the layer without using a roll. Equal state variables cancel even if their values are unknown. Termination of this procedure is enforced by a work bound. It accepts equality only when all unknown terms cancel and the residual affine form vanishes. Budget exhaustion is an unresolved comparison. Duplicated traces can generate repeated identities. Counts in the logs are checks, not claims about distinct algebraic theorems.

The outcome proves the fixed policy has no profitable deviations at any gate of the game with the forced offers. Therefore its value satisfies the optimal equations there, hence those of the original game. The checker and reply choices on all paths are optimal, and uniform termination upgrades local optimality to security against history-dependent deviations.

## Cost and limitations

For m sides, H tables and E packed checker endpoints, raw storage is 16 H m² bytes. The [producer](../src/chapters.cpp) keeps one full graph and one shrinking active copy. It uses at most two orientations at a time, and reads accepted tables from disk. Turns are processed by five-pip bands, with simultaneous reads then disjoint writes in each band. A choice can be discarded if its lower endpoint exceeds a competing upper endpoint for every orientation. This only accelerates production. The [checker](../src/check_chapters.cpp) regenerates all choices. Its dense storage is 16(H+1)m² bytes plus 4(H+1)m² for exact checking, then memory for sparse identities. The dense cost motivates tiling or separate verification groups for long matches.

The [five-point runs](../benchmarks/ch2match.txt) used a single solver thread and under 70 MiB of peak resident memory. The first [checkpoint](../benchmarks/ch2match-start.txt) and subsequent run produced the same 73 files as a fresh uninterrupted computation. Exact verification after unpacking used about 222 MiB. Signed widths are at most 127/2⁵⁶ for that chart. No claim about the full fifteen-checker opening follows from the two-checker fresh-game awards.

## Lossless compression of score tables

Large charts have an alternative representation, DCF1. It uses the same [contact cut](fold.md) as the cubeless archives but works with certified stationary inequalities. Write \(L,U\) for a row in roller coordinates, and \(L',U'\) for a single outward-rounded optimal update, using the same tables in the children. For example, for roll \(d\) the lower contribution to the numerator is \(-\min_y U_{\bar i}(y)\), with the next roller in orientation \(\bar i\). The offer value is the componentwise minimum of the pass and take intervals. Use the componentwise maximum with the roll interval.

By the verifier's two inequalities, \(L\le L'\le U'\le U\). Thus two unsigned differences suffice at every non-seed position,
\[
   r=L'-L,\quad s=U-U'.
\]
Where the lower and upper endpoints are already unchanged under the rounded update these are both zero. At seeds store the lower endpoint and total width. Store the fresh opening intervals once and recheck them after reconstruction. All widths and differences in this format are at most 65,535 units. The encoder fails on overflow.

For decoding, traverse total pips upwards, excluding stored seeds. Each checker child is a known terminal, a seed or a strictly earlier pip layer, by [FoldCut](../DoubleSix/FoldCut.lean). Within one board traverse fields in increasing plan order. A take on this board always refers to an earlier field. Hence the decoder knows both updated endpoints before adding back the differences. Reversing **both** orders allows the encoder to overwrite prices with differences in place. In either traversal, boards in one pip layer are independent.

[DCF1 layout](../src/chapter_fold.cpp) uses little-endian integers. Five unsigned 64-bit words give magic 0x31464344, byte length of the plan, counts of seed and non-seed live positions, and field count. Then come the verbatim plan, the signed 64-bit pairs of opening endpoints in field order, and the following four vectors for each field. Within each vector order positions by roller ID then opponent ID.

1. Seed lower endpoints as signed 64-bit words.
2. Seed widths as unsigned 16-bit words.
3. Non-seed lower differences as unsigned 16-bit words.
4. Non-seed upper differences as unsigned 16-bit words.

[Archive handling](../scripts/chapter_fold.py) verifies the plan, Zstandard stream, parts and SHA-256 of every reconstructed raw table. It can check in memory without saving a second copy of the tables to disk. Digest equality certifies reproduction only. The policy verifier still has to succeed. The [tests](../benchmarks/chapter-fold-test.txt) compare the raw files byte for byte, check thread determinism, re-run the verifier, and reject malformed archives. Run with `make test-fold-chapters`.

[FoldScore](../DoubleSix/FoldScore.lean) proves recovery in Lean for any number of fields. Use zero-based fields and add a fixed bias to signed endpoints. The hypothesis `Fits` requires the correct order between the stored and rounded prices on unsaved rows. `Small` requires 64-bit biased lower seed prices and 16-bit widths or residuals. Given fixed terminal constants and fixed functions converting an accepted endpoint into the price of offering, the decoder recovers both tables. In the proof a checker turn goes to a seed or lowers the pip total, while a take lowers the field index. The integer rank is the pip total times the number of fields plus the field index. Binary parsing, conversion to signed storage, calibration of the offer functions from the plan, and checking the hypotheses on a specific archive are outside this theorem.

## Hypergammon through three match points

For three **original** checkers on 22, 23 and 24 per side the [three-point match archive](../certs/ch3match) includes every positive score through three points with its relevant Crawford status. It includes all subsequent cube ownership states, not just the centered opening. The [30 contexts](../certs/ch3match/plan) require 19 distinct fields. Each contains all 7,953,353 disjoint live boards with at most three checkers per side, including the bar. A side with fewer than three has borne off the difference.

The [independent verification](../benchmarks/sharp-ch3match.txt) checked 151,113,707 distinct values and 5,440,093,452 ordered-roll decisions. With aliases these represent 238,600,590 prices and 8,589,621,240 decisions. Full probability widths are at most \(128/2^{57}=2^{-50}\). Every checker, doubling and response decision, including after a roll made without offering, has a certified optimal selection. The [opening intervals](../certs/ch3match/openings.csv) are fractions with an additional display column. These are results for Hypergammon, where the opening and payment rules reflect an initial population of **three**, so they do not give fresh-game prices in a match played with fifteen.

### Repairs to the policy proof

The [initial attempt](../benchmarks/initial-ch3match.txt) verified the optimal barriers but left 36,735 comparisons undecided. For example, a one-away leader with one man on 22 and one on the bar against a lone checker on 1 had an interval from minus one grid unit to zero after Crawford. A single terminal victory by the trailer ties the match. At this score with the leader off the gammon, zero is a useful bound on both fields.

Keep the policy generated by the **original** prices. For this additional test only, increase the lower endpoint for the leader to at least zero, and decrease the upper endpoint for the trailer to at most zero, wherever the leader has a checker off. For each of the two fields at **every** live board, re-evaluate that policy using the new child intervals. This time use the same selected endpoint on both sides of each interval and the prescribed response to the chosen offer. Require the new policy interval to contain the entire resulting interval. The terminal labels and earlier accepted field still use the original validated bounds. These inequalities prove enclosure for the fixed policy by stopping. They prove the tightened singleton values independently of any claim that the actions are optimal. The verifier then uses them in the original finite cancellation argument. This narrowed 2,021 entries without altering any stored price or choice. All 306,615,534 identity tests and 1,907,689 uses of offer dominance succeeded. Repeated occurrences are included in these counts. [Regression and corruption tests](../benchmarks/profile-regression.txt).

### Exact equality of two opening values

Write \(C\) for the two-away trailer's Crawford game, \(P\) for the three-away trailer's post-Crawford game and \(p\) for the two-away trailer's post-Crawford opening probability. Both opponents are one away. Then in Hypergammon **the fresh values of \(P\) and \(C\) agree exactly**, approximately 0.396389105787. The sets of optimal opening checker plays agree as well. Equal rounded numbers would not establish this conclusion.

After a take in \(P\), the new game is precisely \(C\) in its rewards and available moves. A single is worth half, a gammon or backgammon wins the match and any leader win loses it. No further offer is legal. While centered the trailer wins \(p,1/2,1\) on the three kinds of victory. The opening bounds prove \(p<1/2\). Therefore \(P\le C\) on every board, using the same continuation \(C\) as an upper barrier. The leader may never offer. The trailer at an offer opportunity can obtain at least \(\min(p,C)\), where \(C\) is evaluated on the current board.

On a roll by the leader, let \(c_i\) and \(p_i\) be the two continuation probabilities for the trailer after alternative \(i\). If \(\min_i c_i<p\), the inequalities \(\min(p,c_i)\le p_i\le c_i\) imply equal minima **with identical minimizing sets**. This condition holds for every leader opening throw. It also holds on every leader reply roll after every legal trailer opening move. The [checker](../scripts/first_take.py) verifies the score references and considers all 15 distinct opening pairs plus \(86\cdot21\) replies. No such move is terminal. The [smallest certified clearance](../benchmarks/first-take.txt) exceeds 0.0165 in match probability. Averaging the replies proves equality for every trailer opening action, then maximizing and averaging over the toss proves the assertions. The [two-checker chart](../certs/ch2eleven/openings.csv) separates the two corresponding probabilities, so this is sensitive to the rules and population.

### Reproduce

~~~sh
export OMP_NUM_THREADS=4 OMP_WAIT_POLICY=PASSIVE
make unpack-fold-chapters CHART=ch3match
python3 scripts/match_table.py build/ch3match | cmp - certs/ch3match/openings.csv
PYTHONPATH=src python3 scripts/first_take.py build/ch3match
python3 src/score_query.py build/ch3match --away 2 1 --post --opening --dice 6 3
python3 src/score_query.py build/ch3match 13,17,23 15,15,24 --away 3 3 --dice 5 1
~~~

[Examples](../benchmarks/example-ch3match.txt). The [producer](../benchmarks/ch3match.txt) took 1,401 seconds and 7,765,868 KiB peak. The separate exact replay took 421 seconds at 4,524,312 KiB peak. For recomputation from scratch use a fresh build directory and run `make rebuild-chapters N=3 CHART=ch3match CHAPTER_MODE=match LIMIT=3`. Raw storage is 3,262,581,504 bytes. The [DCF1 archive](../benchmarks/fold-ch3match.txt) is 198,691,006 bytes in five parts. A [reconstruction](../benchmarks/check-fold-ch3match.txt) matched all 19 digests. Run `make check-fold-chapters CHART=ch3match` to reproduce those hashes without writing out the tables.

## Capped Hypergammon money play

With three original checkers, a maximum cube of 64 and no automatic doubles, beavers or raccoons, the [13-field archive](../certs/ch3money) covers 26 contexts. These include ordinary and Jacoby center, the two owners at each cube from 2 to 64, and both scoring conventions. Owned positions coincide across the two conventions, and ownership has no effect at the cap.

The [separate exact policy check](../benchmarks/sharp-ch3money.txt) covered 103,393,589 distinct prices and 3,722,169,204 ordered-roll decisions, representing 206,787,178 prices and 7,444,338,408 ordered decisions with aliases. The widest equity interval is \(196/2^{56}\) current stakes. All 16,275,292 checker overlaps resolved. All doubling, taking and passing comparisons passed without extra overlap tests. This verifies optimal actions in bounded play using the policy proof above. The concrete numerical replay is native.

**Opening throws.** All 15 unequal roll classes give the same unique optimal endpoint under both rules. The [exact intervals and strict margins](../certs/ch3money/opening.csv) compare the chosen lower bound with every rival upper bound. Different traces may reach that same board. The winner of the opening toss has expected equity about 0.116125797887 with ordinary scoring and 0.111779896571 with Jacoby. Before the toss the game is worth exactly zero by symmetry. Only 2–1 is disadvantageous to the first mover. On it, make the 21 point from 22 and 23. An initial guess that ordinary equity exceeded Jacoby equity on every roll failed at 2–1. The certified comparison is that Jacoby moves the equity **closer to zero** for each of the 15 classes.

For a strict cube difference place the roller at 10, 15, 22 against 13, 18, 21 in the two players' own distances, cube centered. An offer is taken for about 0.507946083519 to the roller. Ordinary play without an offer yields about 0.510072269754, so roll. Jacoby play without an offer yields about 0.483399571918, so double. [Rational comparisons and examples](../benchmarks/example-ch3money.txt).

~~~sh
export OMP_NUM_THREADS=4 OMP_WAIT_POLICY=PASSIVE PYTHONPATH=src
make unpack-fold-chapters CHART=ch3money
python3 scripts/money_open.py build/ch3money | cmp - certs/ch3money/opening.csv
python3 src/score_query.py build/ch3money --opening --dice 2 1
python3 src/score_query.py build/ch3money 10,15,22 13,18,21 --jacoby --dice 6 3
~~~

The [producer](../benchmarks/ch3money.txt) used 1,429.5 seconds and 7,762,068 KiB peak. The independent audit used 245.5 seconds and 3,015,580 KiB peak. The [121,148,087-byte stream](../benchmarks/fold-ch3money.txt) [restored all 13 raw digests](../benchmarks/check-fold-ch3money.txt). Rebuild from a clean directory with `make rebuild-chapters N=3 CHART=ch3money CHAPTER_MODE=money LIMIT=64`.

## Last three of fifteen through cube 64

Both sides have at least twelve off. This includes contact, hits and bar entries. No gammon is possible, so Jacoby and ordinary center are identical. At the cap, ownership no longer affects the available actions. The [plan](../certs/ch3late/plan) has 26 contexts sharing 12 fields.

[Independent replay](../benchmarks/sharp-ch3late.txt) certified all 95,440,236 distinct price intervals and all 3,435,848,496 ordered-roll decisions. Counting aliases gives 206,787,178 prices and 7,444,338,408 decisions. The widest interval is \(248/2^{56}\) current stakes. There were 8,140,137 checker overlaps. The verifier expanded 720,816 values, checked 12,770,251 identities and left zero comparisons unresolved. All offers and replies passed directly. The [producer](../benchmarks/ch3late.txt) used 1,935 seconds and 7,762,888 KiB peak. The independent audit used 228.5 seconds and 2,781,244 KiB peak. A [114,344,734-byte stream](../benchmarks/fold-ch3late.txt) [restored all 12 raw digests](../benchmarks/check-fold-ch3late.txt).

### When the cap changes the best reply

[Comparison with the independent unlimited calculation](../benchmarks/cap-difference.txt). Let A be the roller's price **after** the offer is taken, per unit of the new stake, with the opponent owning. A strict take means \(2A<1\), a strict pass \(2A>1\). At each stake the audit compares 7,953,353 boards. Each count in the middle columns requires strict, opposite optimal decisions. Replies are evaluated assuming an offer.

| New stake | Take capped, pass unlimited | Pass capped, take unlimited | Indifferent in both |
|---:|---:|---:|---:|
| 2 | 31 | 0 | 10 |
| 4 | 0 | 275 | 10 |
| 8 | 1,578 | 0 | 10 |
| 16 | 0 | 10,070 | 10 |
| 32 | 61,515 | 0 | 10 |
| 64 | 0 | 316,456 | 5 |

At 64 there are also five strict capped passes for which both replies are optimal without the cap. The other ten-case comparisons are exact point equalities in the grids. The maximum absolute change in centered value is between 6,392,662,582,382 and 6,392,662,582,404 units of \(2^{-56}\) of the initial stake.

**The first 31 differences all follow strictly optimal doubles in both games.** Take the roller on 15 and 16 against 16, 22 and 23, measured in each player's own distances. The capped interval for A in units of \(2^{-56}\) is [36028042999426009, 36028042999426026], strictly below \(2^{55}\). The unrestricted interval is [36028881987222308, 36028881987222327], strictly above. A pass using the uncapped policy costs at least \(1508039075884/2^{56}\) of the initial stake in the capped game. This is a legal pre-roll decision with the cube centered. There is no double before the opening dice.

```sh
export OMP_NUM_THREADS=4 OMP_WAIT_POLICY=PASSIVE PYTHONPATH=src
make unpack-fold-chapters CHART=ch3late
python3 src/score_query.py build/ch3late 15,16 16,22,23
# After reproducing the unrestricted tables
python3 scripts/cap_difference.py build/ch3late build/rwlate3 build/rclate3
python3 src/right_policy.py build/rwlate3 15,16 16,22,23 --center build/rclate3
```

Rebuild in a clean directory with `make rebuild-chapters N=3 CHART=ch3late CHAPTER_MODE=late LIMIT=64`. The [unrestricted tables](center-rights.md#reproduce) are a separate input. The [comparison script](../scripts/cap_difference.py) uses NumPy and requires both underlying verifications.
