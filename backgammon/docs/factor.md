# Contact games without a stored turn graph

For four checkers on a standard 24-point board, each side has 23,751 possible lists, and there are 339,136,154 live disjoint pairs. Storing even one 32-bit endpoint per unordered roll and board needs 28,487,436,936 bytes. Many rolls have numerous legal endpoints. The method below never stores the complete turn graph. Its full-precision plan fits in 16 GiB of RAM.

## Calculation

Pad sorted lists of distances to n with zeros for borne-off checkers. Rank by colex order, with a bar man at 25. Rank zero is a finished side. All checker actions are in the perspective of the current roller. Input is the **opposing** estimate at the end of a turn, negated once, or the appropriate win award if this player has finished. Call the resulting function X. There is no further sign change within a turn.

For a fixed sequence of dice form a pair consisting of the maximum number used and the largest X among prefixes of that length. The empty order gives (0,X). With d first, consider (0,X) and, for every allowed d-step, the optimal suffix at the child with its count incremented by one. Take the lexicographic maximum. Induction covers every legal prefix. All nonempty prefixes of a fixed order start with the same die, so its priority cannot change the chosen suffix. Compare the two orders at the root by length, first die if length one, then X. For doubles only one order is needed.

The [Lean evaluator](../DoubleSix/Factor.lean) produces an actual maximizing legal trace for any natural-valued board price. It uses the same [declarative prefix relation](../DoubleSix/Rules.lean) as the full game. The [packing theorem](../DoubleSix/Tags.lean) verifies the equivalent one-order recurrence with packed value Q times length plus X, for 0≤X<Q. Each d-step strictly decreases the mover's pip count, and either leaves the opponent unchanged or increases their bar count by one.

The [vector code](../src/factor_ops.hpp) computes only 19 reusable scalars per pair. They are X and the six repeated-die orders at lengths 1, 2 and 3. For each possible first die d it scans its legal first actions just once, reading X, all six single steps and the two longer d suffixes at each child. The remaining maximum for a double is selected without encoding length four. For mixed rolls an available length-two sequence overrides either single step. Otherwise use the higher single if possible and the lower one if necessary. A zero sentinel distinguishes the absence of a first action from every real payload, which has a positive bias.

## Why hits are affordable

The mover's colex rank decreases strictly on every step. The opposing rank stays constant or increases to a list with at least one man on the bar. Within a tile of opposing lists, evaluate movers by increasing rank. For a hit into another tile, the needed suffix has already been computed there. The [planner](../src/factor_graph.hpp) assigns a tile a level strictly above the levels of all other tiles its hits can reach. Only tiles intersecting the set of opposing sides with at least one bar man must survive for reuse by another tile. Others reuse one work area per thread. The layers are computed from the hit transitions, including mixed tiles at the boundaries of bar counts.

With M lists per player, g tiles, h tiles meeting the bar set, t threads, w lanes and B bytes per scalar, intermediate storage is

    19 · M · (h+t) · w · B.

At four checkers there are 3,276 opposing sides with a man on the bar. For five this same method already requires over 420 GB at low precision. No estimate presumes unbounded computational resources.

## In-place transposition

The [coarse pass](../src/factor.cpp) has two 32-bit tables in 16-lane tiles. The [wide pass](../src/factor_wide.cpp) uses eight-lane tiles and **one** 64-bit table. Each 8 by 8 block carries a 64-bit mask for its valid live pairs and a 32-bit starting offset. Disjointness is symmetric, so opposite blocks contain the same number of valid pairs.

For a fixed opposing group B and current mover group A, first read all original prices with opponent B as roller against A. Expand the packed block and transpose its entries. Save each negated price as the zero-step field when that mover is processed. All other reads concern already evaluated partial turns. Once the block is in registers, the output for A against B fits exactly into the old space for B against A. Alternate the mapping of logical block coordinates to physical offsets at each iteration. Each block is read and overwritten by one task. No full copy is needed. Full-size external records are written in a common canonical order regardless of parity.

At n=4 and four threads the principal allocations are 10,579,645,440 bytes in the coarse pass and 14,810,952,032 bytes in the wide pass. The latter includes 2,713,089,232 bytes for all live values, 410 persistent opponent tiles, four working tiles and the mask/offset directory. Add ancillary arrays, system memory and the file cache. The width in a wide producer log labelled `diagonalWidth` samples diagonal blocks only. The independent replay calculates the **global** width.

## Value and policy certificates

Let F(v) average over the 36 ordered dice the maximum payoff of each move, paying −v of the successor or the signed terminal award. With roller signs F is order reversing. Start at the minimum possible price. Odd iterations are rounded upward, even ones downward. One bound suffices to start an iteration. The two most recent estimates give L and U. Independently require

    L ≤ U,      36L ≤ 36F(U),      36F(L) ≤ 36U.

These tests use integers, with no rounded division on the right. The [stopping argument](theory.md) gives enclosure. For a one-sided lower security policy at every checker gate choose the legal successor with smallest upper price for the opponent. These inequalities are sufficient for that guarantee throughout play. Every completed replay also checks the last iteration exactly, so an accidentally coarse barrier cannot substitute for the requested update. Resuming from an arbitrary file still requires replay.

The [independent verifier](../src/check_factor_wide.cpp) generates pieces by counts and reconstructs the die steps, hits and orientation using a [separate rank calculation](../src/factor_men.hpp). It examines the empty move, all first steps and **both orders of every two-step prefix**. For doubles it appends up to two more plays using a lookup for that repeated die. In the low-precision [checker](../src/check_factor.cpp) this stores only endpoint minima. In the wide version it stores up to two distinct IDs, including underuse penalties.

Choose first by (upper price, ID). Retain a rival minimizing lower price among all **different** legal endpoint IDs. If a partial set lacks this global winner, the set's own winner and rival together still include its minimum lower price. If the set contains the global winner it must have chosen that same winner. Thus this two-element summary composes under unions, preserving both minima and the test for an overlapping rival. Repeated paths to a single ID cannot defeat this check. See the [Lean summary lemmas](../DoubleSix/Rival.lean).

At an overlap the [generator](../src/factor_refine.cpp) attempts to compute exact point prices recursively. A busy state, a depth limit or an inexact division can make it fail. Its output carries no authority. The final verifier makes its own list of overlapping decisions. The [correction checker](../src/factor_proof.hpp) requires each point to be inside the original enclosure. It re-enumerates the full legal traces at affected decisions, and checks **both** Bellman inequalities at each changed row. These conditions establish the refined enclosure even if there are cycles. See [sparse refinement](../DoubleSix/Sparse.lean).

Use the lexicographic minimum of **(refined upper price, original upper price, successor ID)**. On every unmarked decision the raw choice was separated, hence it still has smallest refined upper endpoint and wins this tiebreak. At a marked decision check that the chosen refined upper price is no larger than the refined lower price of every other ID. The second key matters. If old prices were [0,2] and [2,3], and only the second changed to the point 2, choosing arbitrarily on equal refined uppers could select 2 even if the first is worth 1 to the opponent. Lean checks both this counterexample and the inheritance result.

The proofs concern the mathematics and Lean algorithms. Native code, machine instructions, layouts and generated values have separate tests and independent native replay. They have not been refined to a Lean machine-code model.

## Wire format

The high precision grid files `.prev` and `.last` each begin with eight little-endian unsigned 64-bit integers. They give magic 0x32465344, n, single-win flag, iteration index, scale S=2⁵⁶, bias, M and the live count. Bias is 3S+1 for original n and S+1 for last n. The subsequent 64-bit prices are bias plus S times equity, in order of increasing roller and then opponent ID, skipping all nonlive pairs. The [reader](../src/factor_query.py) deletes forbidden point coordinates and computes the opponent's colex ID in the smaller alphabet to find a price directly. Even indices are lower bounds and odd indices upper bounds. Sum and round the 36 prices before subtracting the bias. The unsigned sum including a ceiling adjustment is at most 36(6S+1)+35, below 2⁶⁴.

The coarse format starts with 16 unsigned little-endian 32-bit integers. They give magic 0x31465344, n, single-win flag, iteration, scale S=2²⁷ or 2²⁸ for single wins, bias as above, M, number of tiles and eight zeros. Then each increasing opponent tile lists 16 prices for each mover in order, including unused slots. To convert the uncentered price P to a finer grid of scale R use 1+(P−1)R/S. All integer scale conversions are exact.

Correction files contain increasing pairs of decimal row ID and nonnegative offset z. The ID is roller rank times M plus opponent rank. The exact signed value is the original lower bound plus z/(2⁵⁶ · 36¹²). IDs 0 through 2 are reserved for losses by single, gammon and backgammon. In the last-checker setting the physical labels are retained and every loss is one. Flag files are temporary pairs of 32-bit board ID and a 21-bit mask, dice in order 1–1, 2–1, 2–2, 3–1 and so on. The final replay does not accept an external flag file.

## Reproduction

The production path requires AVX-512F on an x86-64 CPU. The proof reader needs C++20, 128-bit integers and OpenMP, with no vector instructions required by the source. Override `PAR=-fopenmp` for portable replay compilation. Use Linux little-endian.

```sh
make test-factor
OMP_NUM_THREADS=2 make reproduce-factor2
OMP_NUM_THREADS=2 make reproduce-factor3
make compare-factor
python3 src/factor_query.py build/fw3full --opening --dice 6 3
python3 src/factor_query.py build/fw3full 15,17,24 13,13,23 --dice 4 2
```

To regenerate the point proof from scratch or check a saved point file, after reproducing the high precision grids run

```sh
build/check_factor_wide 3 build/fw3full flags=build/replay.flags
build/factor_refine 3 build/fw3full build/replay.flags build/replay.delta
cmp build/replay.delta build/fw3full.delta
build/check_factor_wide 3 build/fw3full proof=build/replay.delta
```

For the last n of fifteen append `late` at **each** solver, refinement and replay step. For restarts add `every=25` when starting and `from=BASE.save` when continuing. The step count is additional steps. Either parity is accepted. For instance, twenty more wide steps from an odd or even wide output work with `build/factor_wide 3 build/extension 20 from=build/fw3full.last`. Use `coarse` only when loading the 32-bit format into the wider pass. Every new grid pair needs a fresh replay and any corrections must refer to its actual endpoints.

| Original checkers | Live | Coarse steps | Wide steps | Global width in units 2⁻⁵⁶ | Overlapping decisions | Exact points | Policy replay |
|---|---:|---:|---:|---:|---:|---:|---|
| 2 | 106,552 | 0 | [232](../benchmarks/factor-wide2.txt) | 67 | 26,374 | 2,789 | [Log](../benchmarks/policy-wide2.txt) |
| 3 | 7,953,353 | [158](../benchmarks/factor3.txt) | [184](../benchmarks/factor-wide3.txt) | 38 | 742,040 | 70,693 | [Log](../benchmarks/policy-wide3.txt) |
| 4 | 339,136,154 | [162](../benchmarks/factor4.txt) | [230](../benchmarks/factor-wide4.txt) | 33 | 7,976,078 | 720,424 | [Log](../benchmarks/policy-wide4.txt) |

Under the measured two-thread workload, the Hypergammon passes took 31.972 and 62.059 seconds. Final replay took 9.486 seconds. Peak producer RSS was 250,400 KiB, versus 3,945,264 KiB in the [earlier graph run](../benchmarks/contact3.txt). Timings were taken under changing concurrent load. Every [cross-checked interval](../benchmarks/factor-cross.txt) overlaps the corresponding earlier enclosure. Thirty three-checker intervals extend beyond an earlier endpoint. All point corrections agree exactly in rational value.

[Regression tests](../benchmarks/factor-tests.txt) compare every two-checker value on an early iteration, verify rank and policy extraction, restart at either parity and reject omissions and corruptions. [Lean output](../benchmarks/factor-lean.txt) includes the theorem dependencies. The 24-point four-checker program is an experimental target until both verification stages succeed on an entire pair of grids.

## Bar lookups and rejected acceleration

A landing point and an opponent tile determine every blot destination independently of which checker lands. The optimized producer caches this information for the whole tile. If hits point into at most two destination vectors, it can load those vectors once per field and select lanes by a permutation. A constant landing address needs only a broadcast. The general case uses a masked gather. Fields for the same repeated die at lengths two and three are adjacent. A tile row without a single legal input pair cannot feed a valid parent, since each legal step preserves disjointness. Its temporary fields are skipped. The active-lane masks apply at each child selection and invalid suffix lanes can never become chosen continuations.

`make probe-factor` checks the two endpoint files after 16 and 10 steps from scratch in each precision for Hypergammon against hashes from the earlier implementation. The [workload probe](../src/factor_probe.cpp) then times 224 opposing groups at four checkers, redirecting hits to a small temporary area of **synthetic values**. [Results](../benchmarks/factor-probe.txt). The first column is bytes per scalar. The probe measures work, with no claim about four-checker values. The [full regression](../benchmarks/faster3.txt) used one thread for all 158 coarse and 184 high-precision steps, reproduced both [published digests](../certs/fw3.sha256), and passed independent replay of all 286,320,708 ordered decisions with the same exact points.

`make reject-mix` reproduces a failed idea in a temporary directory. After each of steps 36, 48, 60 and 72 of the coarse three-original-checker computation, replace a candidate x by x plus the truncation toward zero of 0.43 times (previous − x). Allow the resulting iterates to cross. Resume the ordinary recurrence through step 148. The [final update is correct](../benchmarks/reject-mix.txt) and no width exceeds 25/2²⁷. Nevertheless 604,453 rows fail the enclosure tests. Mixing in this way loses the order argument, even if the final pair appears ordered. The production path retains the full one-sided sweeps and the independent tests of **both** inequalities.

## Four original checkers

The first coarse enclosure now covers every live checker board, including hits, the bar and ordinary gammon and backgammon awards. [Generation](../benchmarks/factor4.txt) took 1,299.114 seconds at four threads with 10,339,056 KiB peak RSS. The [separate verifier](../benchmarks/check-factor4.txt) spent 101.144 seconds, 7,645,296 KiB peak. It checked 339,136,154 live boards, 12,208,901,544 ordered roll decisions and 90,564,708,531 prefixes, with no failure of either enclosure inequality or the final update. The maximum interval width is \(60/2^{27}\) in signed cubeless equity. This stage makes no assertion that the maximizing decisions on either one grid are optimal.

To reproduce, allow 11 GB free RAM and 5 GB disk and run `OMP_NUM_THREADS=4 OMP_WAIT_POLICY=PASSIVE make coarse-factor4`. This uses [the fixed iteration count and two digests](../certs/f4.sha256). On the original platform the early-exit condition `gap=64` first held after step 162. The optional checkpoint argument `every=35` consumes an additional 2.26 GB on disk.

### Exact policy and certified equity intervals

**All 339,136,154 live boards** now have an exactly optimal checker policy under ordinary cubeless scoring with four original men per player. These are static nonoverlapping boards with both players active, including bar states. With four men a side cannot close its board. Reachability from a designated start is unnecessary.

After the coarse stage, 230 [high-precision steps](../benchmarks/factor-wide4.txt) brought the total to 392. [Independent integer replay](../benchmarks/check-factor-wide4.txt) bounded every signed value in an interval of full width at most \(33/2^{56}<4.58\cdot10^{-16}\). The verifier reconstructed all 90,564,708,531 second-step prefixes and tested the Bellman inequalities. The final pass used the following refinement.

| Measure | Count |
|---|---:|
| Ordered decisions | 12,208,901,544 |
| Ordered decisions with overlapping first and rival prices | 14,584,502 |
| Such decisions after exchanging dice | 7,976,078 |
| Affected pre-roll boards | 2,888,751 |
| Exact point corrections | 720,424 |
| Actions changed from the raw upper-price choice | 0 |
| Unresolved after independent replay | 0 |

The [generator](../benchmarks/refine-wide4.txt) found no unequal overlapping trace prices. The [final independent checker](../benchmarks/policy-wide4.txt) rebuilt the flags, verified all point equations and checked every rival, with zero point errors. A repeated successor ID represents the same continuation. The deterministic policy minimizes the raw upper endpoint in opponent coordinates, then the successor ID, with any legal trace to that ID. The proof of this tie-break follows from the verified zero change count. Individual prices beyond the exact points are still enclosed. These are native integer checks. The Lean proof of the turn optimization and the stopping argument do not verify the native execution.

[Embedding check](../benchmarks/embedded4.txt). Padding each side with an off checker is an independent check on a substantial subdomain. All 7,953,353 last-three intervals lie inside the previous single-award tables. The two certificates agree exactly at every one of the 63,559 common corrected points. All 601 independently derived last-one rational values lie in the new intervals.

For a fresh game we set one checker at each of 21, 22, 23 and 24 per player. [Opening extract](../certs/opening4.json) includes a legal trace for each of 210 distinct endpoints across 15 unordered rolls, the selected traces and rational bounds. The conditional value to the opening roller lies in

\[
\left[\frac{26316331159255669}{360287970189639680},
\frac{5263266231851163}{72057594037927936}\right].
\]

The midpoint is about 0.0730424919416654 points. Before determining the opening roller the signed value is zero by symmetry. [Opening list](../benchmarks/opening4.txt) and [6-3 example](../benchmarks/factor-opening4.txt). Both 6 then 3 and 3 then 6 can reach the selected board.

### Regeneration

Use a little-endian machine with AVX-512F for generation, four threads, at least 16 GiB available RAM, and 11 GB free disk without checkpoints. The coarse pair occupies 4,514,590,208 bytes, the wide pair 5,426,178,592. The source, [SHA-256 digests](../certs/fw4.sha256), [2,112,452-byte compressed point file](../certs/fw4.delta.xz), opening prices and measured logs are versioned. Use the [lossless archive](fold.md#four-original-checkers) and run `make unpack-factor4` for the 177-second decoding path followed by the policy check. A full recomputation is also available.

```sh
export OMP_NUM_THREADS=4 OMP_WAIT_POLICY=PASSIVE
make reproduce-factor4    # includes checking, opening and embedding
# If the coarse results already exist, start at make wide-factor4.
# To recheck a saved wide pair, use make verify-factor4.
python3 src/factor_query.py build/fw4full --opening --dice 6 3
python3 src/factor_query.py build/fw4full 4,8,18,25 3,9,13,22 --dice 5 3
```

The wide producer took 3,393.002 seconds with 14,472,788 KiB peak RSS under shared load. Final replay took 318.678 seconds with 11,626,356 KiB. For extra restart protection add `every=40` to the wide invocation, allowing another 2.72 GB for the checkpoint. The raw flags can also be regenerated using the three-command sequence above with n=4 and base `build/fw4full`. Allow a few hundred megabytes extra for audit flags, corrections and compressed traces.

## Last four of fifteen

Now both players have borne off at least eleven checkers. Keep all 24 points, contact, blocks, hits, re-entry and the higher-die choice, and pay one on every win. This covers standard cubeless subgames and the last four in a one-point match. A value \(v\) in roller signs gives winning probability \((1+v)/2\).

After the [182-step coarse run](../benchmarks/factor-late4.txt), [230 more steps](../benchmarks/factor-wide-late4.txt) used 56 fractional bits. [Independent replay](../benchmarks/check-factor-wide-late4.txt) checked all 339,136,154 live placements and 90,564,708,531 two-step prefixes. The largest full width is \(33/2^{56}\) in signed units or \(33/2^{57}\) in win probability.

| Certified comparisons | Count |
|---|---:|
| Ordered checker decisions | 12,208,901,544 |
| Decisions with overlapping raw intervals | 12,427,895 |
| Overlaps counting each unordered roll once | 6,897,830 |
| Distinct affected boards | 2,890,538 |
| Exact point corrections | 601,477 |

[Refinement](../benchmarks/refine-wide-late4.txt) needed five levels at most, without cyclic references. The [policy replay](../benchmarks/policy-wide-late4.txt) independently checked each point equation and rival decision. No unresolved comparison or policy change remained. Thus minimizing the raw opposing upper endpoint with successor ID as tie-break is optimal at every board and dice outcome. The point file is needed to prove this fact. The remaining pre-roll values are certified intervals. These are results of native integer programs.

The [embedding check](../benchmarks/embedded-late4.txt) used the two earlier independently computed domains. All 601 exact last-one prices lie inside their new bounds. All 7,953,353 raw intervals for last-three boards are contained in the earlier intervals. Of these, 1,089,043 have both raw endpoints identical. All 63,559 common exact points agree.

The [grid hashes](../certs/fws4.sha256) include the uncompressed [correction file](../certs/fws4.delta.xz). Use the same machine requirements as the four-original calculation. The fine pass took 3,483.184 seconds and 14,472,688 KiB peak RSS. Set `every=40` in the fine command for restart files.

```sh
export OMP_NUM_THREADS=4 OMP_WAIT_POLICY=PASSIVE
make reproduce-late4       # includes both precisions and replay
# From a saved coarse pair, use make wide-late4.
# From a saved fine pair, use make verify-late4.
python3 src/factor_query.py build/fws4full 4,8,18,25 3,9,13,22 --dice 5 3
```

[Example query](../benchmarks/last-four-query.txt). With the roller on 4, 8, 18 and the bar, the opponent on 3, 9, 13, 22 in its own coordinates and a 5–3, entering with the 3 and moving 8/3 with the 5 is optimal. Both moves hit, first on the opponent's 3 and then on the opponent's 22. The equity after the roll is enclosed between 5,095,451,738,729,535 and 5,095,451,738,729,563 in units of \(2^{-56}\).

The [lossless archive](fold.md) is also available. Run `make unpack-late4` to reconstruct the fine pair and recheck the certificates without the 412 iterations.

The [two-right variant](rights.md) reuses the checker recurrence for cube ownership. Its bar directory omits every block in which no lane is legal, making room for a second full-precision grid.
