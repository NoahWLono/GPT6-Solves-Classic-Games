# Research ledger

## 2026-12-20 UTC · Intake

* Baseline 22d04bf, existing checkers files preserved. Four CPU quota, 16 GiB memory, about 30 GiB free disk at intake. CPU-only. No paid infrastructure. Lean 4.19.0, Mathlib pinned to the matching tag. Binary cache gave HTTP 403, building needed modules from source.
* Verified WBGF, USBGF and checker-guide snapshot hashes locally. Publication is by manifest and fetcher because the rule texts retain separate copyrights.
* First targets are all six-point one-player minimum-mean times and two-player win values. Distinguish the objectives. For a first run allow 54,264 boards times 21 roll classes, under 2 GiB and minutes of CPU for single-side generation. The two-checker alternating game has 729 live states. Use exact integer numerators and a common denominator by remaining depth.
* Open issues include full-board reachability, numerical bounds for large slices, formal refinement of compiled code, and money-play integrability.

## 02:43 · Specification and analysis

* Reference kernel and seven Python tests including a 15-turn witness from the opening. A test originally expected a redouble pass at 3-away on a 2 cube to end the match. Corrected the test to 1-away.
* [Theory](theory.md) gives a quantitative stopping proof, finite bounded-payoff saddle argument and an undefined unrestricted-profile expectation (growth 100/81). These are mathematical arguments with executable witness checks. Formal proof status is tracked separately.

## 02:44 · Exact home-board checkpoint

C++ found 54,264 single sides including empty, 9,208,660 distinct per-roll endpoint edges and maximum turn depth 33. Independent Python replay checked 54,263 live minimum-mean rows, 36 one-against-one and 729 up-to-two live win rows. With two sixes each the on-roll win probability is 410592493/544195584. Lean replay pending.

For up to six checkers each, 923²=851,929 live pairs, about 18 million chance classes and less than 200 MB uncompressed text. Budget 5 minutes and <1 GiB for the Python replay. Exact integers, no GPU.

## 02:46 · Six against six

Exact win6 C++ generation 2.812 s, peak 56,320 KiB. Independent verification passed all 851,929 live positions in 41.531 s, 307,840 KiB peak. Time15 C++ generation 1.287 s and 98,856 KiB, Python replay with graph export 8.983 s and 98,856 KiB reported. Measurements by scripts/measure.py in this shared environment. Timing varies under concurrent builds. No source-engine data used.

## 02:47 · First Lean replay and full home-board budget

Lean 4.19.0 kernel checked all 729 win2 Bellman rows using the padded pair game, 45.414 s, peak RSS 4,727,312 KiB. The replay theorem printed no axiom dependencies. Separate soundness bridge under development.

The bounded ordinary equity solver ran 9,012,004 live pairs at n=8 in 0.686 s on up to three threads, peak 41,584 KiB. Plan n=15 with 54,263² live pairs, 4·54,264² bytes mapped, 9,208,660·54,263 endpoint probes, 3 CPU threads and no GPU. Allow 5–30 min generation and up to an hour independent replay (I/O dependent). Scale 2^30−1. Depth ≤66 implies value error ≤33/(2^30−1) points. Checkpoint every five pip strata. A generated multi-GB matrix is local, with code and verification metadata for regeneration in Git.

## 02:50 · Contact solver plan

For n=1,2,3 total checkers per player, normalized static live counts are 601, 106,552 and 7,953,353 including non-start-reachable test positions. Cubeless, gammons and backgammons relative to n. Pilot n=2 before launching n=3. Precompute legal endpoints with 24-bit child IDs, estimate up to 5 GiB plus <0.5 GiB vectors at n=3. Iterate outward-rounded 64-bit intervals (scale 2^56). Allow tens of minutes for ~100 sweeps and minutes for independent full replay. Avoid simultaneous large replay working sets. Store a raw pair of endpoints locally and publish compressed bounds.

## 02:52 · Full six-point residual replay passed

All 2,944,473,169 live pairs in the ordinary cubeless home game passed the independent graph residual test. No violations. Generation 195.418 s wall, peak 11,554,080 KiB. Verification 65.301 s, peak 11,608,996 KiB. See the two hashes in certs/home.sha256. Values within 33/1073741823 and implicit policies within 66/1073741823 points. No formal kernel replay of this full matrix.

The n=1/2 contact pilots passed independent replay at max widths 96 and 120 units of 2^−56 (66 and 227 Jacobi sweeps). The independent rank check caught a padding error for n<3 in the verifier itself. Fixed to rank with the configured checker count. Pilot n=2 used 5,966,773 edges, 2.559 s and 30,988 KiB. Plan n=3 with up to 700 sweeps, early stopping at 128 units, checkpoints every 10.

## 02:54 · Exact contact and declarative Lean rules

Reduced one-checker contact from 601 equations to 25 affine boundary variables. Python rational replay passed all 601 Bellman equations with all legal deviations, including bar hits. Regeneration and verification took 2.104 s, peak 17,152 KiB. Contact n=2 certificate packed and unpacked, independently rechecked. Lean checker relation and executable enumeration now proved equivalent. Conservation, disjointness, re-entry, hitting, bearing-off implications, single-step permutation symmetry and roll-swap membership checked. No claim of equality between the Lean and compiled whole-board implementations.

## 02:57 · Lean witness, cube and progress

Lean checked the 15-turn witness from the standard layout, opening head and both dance counts, using the full declarative move generator. It proved the 2700 bound on the parity potential, decrease by at least the move count for even turns, availability of an even move on at least one side under the entry invariant, and preservation of that invariant along even prefixes. Also checked stake doubling, ownership, response, post-Crawford and match-size inequalities and opening support. Full almost-sure termination is still a paper proof.

Next escalation is exact rational cube analysis for the one-checker contact game. Each stage uses one or two roller-relative contexts (up to 1202 states) and at most 50 renewal variables. Budget <1 GiB for short matches and small stakes, allow minutes per experiment depending on rational bit growth. All policy guesses require complete exact Bellman rechecks.

## 02:58 · Cube pilot

One checker per side, capped ordinary stakes through 4 and match through 3. Exact solver self-check successful with 1459- and 1660-bit maximum reported denominators respectively. Independent replay pending. For cap 64 expect 13 contexts, permit 2 minutes, 0.5 GiB and tens of MiB. For a five-point match expect under 200 contexts, allow 10 minutes and 1 GiB for denominator growth. All stages use integer elimination on at most 50 unknowns.

## 02:59 · Next race slice

For n≤3 men left per side out of fifteen, a conditioned non-contact slice has 587,926 live pairs. Target exact cubeless and three relative cube rights for ordinary money with no cap, 56.5 MB raw at 24 bytes per field. Horizon ≤37 by the sum of half-pips ceiling bounds. Allow ten minutes single-thread Python, <1 GiB, followed by C++ replay. Because both players have already borne off at least one checker, only singles remain. No claims for arbitrary 15-on-board races.

## 03:01 · Checked exact cube slices

* Three-left non-contact standard races, 587,926 pairs, 2,351,704 exact values (off, opponent, centered, owned). Independent C++ verifier passed, 4.954 s wall, peak 81,876 KiB. Python 22.187 s, 182,912 KiB generation.
* One-checker contact capped money through 64 with and without Jacoby, each 13 contexts times 601 positions. One-checker match to five, 104 contexts times 601. All passed separate exact rational replay, with opening and score resets. Pilot cap four and length three also passed. The first replay attempt on the larger match raced an unfinished XZ stream and failed with EOF. After completion replay passed, and the generator now writes a temporary file and publishes it by rename.

## 03:05 · Formal security and new experiment

Lean/Mathlib derived attainability and unilateral security for the finite two-checker tree, including mixtures. Generic block-contraction, convergence, residual, depth-error and geometric survival lemmas also passed direct elaboration. Integrated rebuild in progress.

Proposed normalized cube experiment on the same contact graph. Four relative rights including Jacoby center. Use 32-bit grid endpoints with signed 64-bit accumulation and test n=1,2 before full n=3. A Bellman bracket for stake-normalized equations alone does not validate the infinite-stake game. Need an integrability or strategy restriction argument for any inference.

## 03:05:40 · Hypergammon compute

Cubeless raw table reached 116 grid units maximum width in 315 sweeps over 889,942,653 edges. Independent verifier running. Normalized cube pilots n=1 and 2 reached 124 and 122 units (scale 2^28) in 33 and 119 sweeps. Launch n=3 at ≤450 sweeps. Estimate <6 GiB, 344 MB raw, 10–40 min CPU-limited. Do not infer money payoff from the Bellman experiment alone.

## 03:07 · Cubeless Hypergammon independently verified

7,953,353 live states passed direct replay, maximum width 116/2^56 points. Generator 804.456 s wall, 1572.349 CPU s, 3,945,264 KiB peak. Independent verifier 48.293 s wall, 100.578 CPU s, peak 169,648 KiB. Chunk round trip compared to the raw data. GNU manual example ADAAAQAkIAAAAA (roller 15,17,24 versus 13,13,23) rounds to −0.168 as reported. Winning the opening die comparison is worth about +0.08367954447 points conditional on winning that comparison, before learning the particular non-double. Pre-toss equity is zero.

The stronger one-sided expected stake barrier attempt for the normalized cube passed at n=1 but exceeded the numerical budget at n=2. That failure proves neither divergence nor nonexistence. The n=2 policy **pair** barrier converged. Independent replay of cube equations and moment witnesses is pending. Mathlib source build and integrated lake build both succeeded.

## 03:14 · Lean full-size existence results

Force_all now proves that from any valid unlocked board the dice can force completion in 5,411 turns. The argument uses doubles only, with repeated same-lane entry until the simultaneous-bar case clears or an even move becomes available. Uniform_tail and almost_sure bound finite-horizon survival, for arbitrary choices including mixtures, by (1−36^−5411)^k at k blocks. This is a different, weaker numerical bound than the paper's 5,410-turn construction. Arena.dependence lifts it to the nested max/min/roll operator. Full.cubeless_value, money_value and match_layer_value proved unique fixed points over the concrete 15-checker state type (the last conditional on award continuation values). These are existence proofs. No full-board numerical table or full game strategy evaluation was computed.

## 03:15 · Policy and match extension

Arena.saddle proves simultaneous pre-roll saddle inequalities for all positional selectors. Full.unique_openings recursively resolves the opening values at all scores, and Full.sufficient proves that using the match length as a cube exponent cap removes no legal offer. This is a noncomputable formal construction, not a numerical evaluation. The Lean tree explicitly uses every legal turn, with an immaterial duplicate leaf.

Full n=3 effort after cube iteration will use two additional independent certificate types. The fixed-pair expected-stake bound needs about 6 GiB including the graph, 172 MB raw and likely under 100 sweeps. The positive-probability win ranks against arbitrary unilateral choices need around 5 GiB, 43 MB raw and an expected 10–30 sweeps. Budget 30 minutes and allow failure, since existence of either witness is not assumed. Pilot n=2 validated both.

## 03:19 · Further reduced contact work

A three-checker **win-only** table also solves the closed standard cubeless slice with at most three active checkers left on each side, since both players have borne off. Reuse the ~3.6 GB graph with terminal overrides, 172 MB raw and signed 64-bit endpoint pairs. Based on the scoring Hypergammon run, budget 20 minutes with up to three CPU threads and allow an additional full residual scan. Cross-check all ≤2 pairs against the existing three-original-checker game after inserting the extra off checker. The existing three-original table agrees with ordinary single-win scoring only when both have at least one off.

## 03:20 · Three-part normalized certificate passed

All 7,953,353 Hypergammon positions passed the independent interval, expected-stake pair and win-rank tests. Maximum width 122/2^28 per unit, maximum owned stake bound 715/16, positive ranks ≤8. The proof is [conditional on the deviating expectation being defined](stakes.md). Pair finiteness is checked separately. Lean no_escape proves the analytic limiting implication assuming the finite-horizon and rank inequalities. The C++ instance checks are external to Lean. All three chunk archives round-tripped. Maximum widths at n=1 and n=2 were 124 and 122 grid units. At n=1 and n=2 the corresponding stake maxima were 228/16 and 430/16, ranks 3 and 6.

## 03:21 · Expanded exact non-contact race plan

The next closed slice has 17,550 one-side IDs, 10,477,351 live pairs and 41,909,404 exact fields. At up to four remaining checkers each, the half-pip ceiling proof gives 49 turns. Use 36^49 as scale, four 32-byte words per record. Raw output 1,341,100,928 bytes, expected Python RAM 4–6 GiB extrapolating from 183 MiB at three. Budget 30 minutes on one thread plus a few minutes for separate streaming validation. Retain a digest and rebuild instructions for the large output.

## 03:25 · Mixed deviations and certified approximation

Lean History proves security at every finite horizon for mixed trees with fresh choices at each turn history, passes and legal post-roll selections. History_saddle covers every convergent sequence of block-horizon rewards of such deviations. Greedy_reward proves the greedy pair actually has the claimed limit. This finite-tree limit formalization does not construct a probability measure on infinite histories. Approx.certified gives policy security for any pair of verified barriers. Finite_certificate proves existence of a finite common iteration depth for every positive tolerance given initial barriers. The bound is uniform and far too pessimistic for actual full-board computation.

## 03:28 · Four-left race verified

Computed 10,477,351 pairs with 41,909,404 exact fields, using 3,031,900 KiB peak RSS and 328.310 s wall. The C++ verifier with 320-bit accumulators and explicit 36-roll replay passed in 84.730 s, peak 1,687,156 KiB. Every 3-left race field agreed exactly after rescaling. The complete four-left home overlap (43,681) lies inside the earlier 15-checker home bounds. See scripts/overlap.py. The 1.34 GB raw file is reproducible from source.

## 03:29 · Constructive finite-depth theorem

Lean Executable proves an equality between running the rational evaluator on 15-checker boards at any requested depth and the corresponding real Bellman iterate. Initial proves sufficient bounds from cash rewards. Depth.capped provides a computable common depth for absolute tolerance 2^−b for cap 2^k, using a geometric tail bound. This is an algorithmic theorem, not a claim that evaluation at that depth is feasible. Even its turn count involves 36^5411. No numerical equilibrium from the full standard opening was obtained.

## 03:31 · Unrestricted home pilot design

For every six-point home pair the pip graph is acyclic, even with a normalized unlimited cube. Compute opponent-owned and roller-owned lower and upper bounds first. On any accepted double, the value starts at twice the opponent-owned roll. Reuse this boundary in separate centered ordinary and Jacoby passes. A full three-int16-field scalar database would need 17.67 GB before error radii. The first pilot uses directed integer intervals in two owned fields (16-bit lower and a byte for width per field, scale 16,383). For 10 left, size 8,008² × 6 bytes ≈385 MB and order 10¹⁰ action visits. Budget 3 minutes, under 1 GiB. Check max widths, overflow and compression before scaling. No paid compute.

## 03:32 · Standard late contact

7,953,353 live pairs, 323 interval iterations, width ≤123/2^56 signed points. Solver 742.769 s wall, verification 27.928 s wall. All 587,926 no-contact fields enclosed their exact single-win values. The two different three-checker games intersected throughout the 106,552-state domain where scores must coincide. The standard game has at least twelve off each, no gammon is possible.

## 03:33 · Home pilot and disk plan

10-left owned rights finished in 4.969 s including checkpoint writes, peak 390,808 KiB, preliminary width 26/16,383. Only the two upper endpoints are needed in the certificate. Lower endpoints can be derived row by row directly from the upper table, first for opponent ownership and then for the owned offer. This saves 5.89 GB of persistent state at full scale. Before the large calculation, test a reversible 2D difference codec on the checked cubeless table, streaming its 11.78 GB in slabs, with a raw worst case plus header (fallback if incompressible). Budget 5 minutes, 256 MiB scratch and two full checks to recover the raw digest. Do not retire a regenerable raw copy unless exact round-trip is checked.

## 03:35 · Full owned-cube run

The 10-left pilot recomputed with the revised width-free checkpoints, matched byte for byte, and passed both independent Bellman scans. The cubeless matrix compressed to 9,542,321,788 bytes in a seekable format, 31.271 s. Both direct comparison and a second full decode to the original SHA-256 passed. Keeping the compressed table and retiring its redundant raw copy to make room. For 2,944,473,169 live pairs the two upper fields take 11,778,326,784 disk bytes. Gap bytes consume 5.89 GB anonymous RAM while mapped pages can be discarded. Three CPU threads, around 499 billion action visits per scan based on row counts, projected 5–25 minutes to generate and 3–15 minutes for two independent passes. A checked width above 255 units will stop this attempt. The solve is for ordinary points in current-stake units. A centered ordinary or Jacoby cube still needs a later pass.

To make space for the later centered runs, compress the 1,341,100,928-byte race4 stream using single-thread XZ preset 2. Budget 128 MiB memory and 1.36 GB output in the worst case, 10 minutes. Retain the raw SHA-256 and compare all bytes on decompression. This is optional storage, independent of the exact identities.

## 03:38 · Release asset upload unavailable

Git push and the release metadata API succeeded. GitHub's separate asset host rejected the first data part and a small checksum file with HTTP 401. The main API URL does not implement the binary upload endpoint (404). No assets were attached. Changed the prerelease description to a source checkpoint and corrected the storage instructions. Keep large checked raw data or its verified lossless encoding locally. Publish smaller archives and full regeneration and replay steps directly in Git.

## 03:40 · Lossless exact value compression

Direct XZ of the four-left exact table took 206.218 s and about 558 MiB, with byte comparison and SHA-256 replay. A pilot using divisibility by powers of 36, equality to a previous field, and the explicit take/pass expression reduced a systematic 1-in-193 sample to about 1.13 MB. Estimated full 218 MB. Allow ten minutes and 512 MiB peak for encoding, then test independent decoding against the published raw digest. Retain the more compact version in Git after successful full validation.

## 03:42 · External baseline

Use GNU Backgammon 1.08.003 (Debian 13 packages, standalone outside this repository) strictly as an optional benchmark. Its own makebearoff for 6×6 is expected to generate 924² ×8 bytes plus header, under 8 MB on disk. Budget 3 minutes, 256 MiB. No engine sources, weights, tables or linked libraries from GNU Backgammon are incorporated. Compare measured outputs with independently certified exact rational values.

## 03:43 · Exact six-by-six cube benchmark plan

The official GNU Backgammon makebearoff run completed in 22.160 s, 227,764 KiB peak, 853,776 records including absorbed states. The independent comparison needs exact four-field data on the same 851,929 live pairs, including the pairs with more than four active checkers. Specialize the verified race arithmetic to six points and six active checkers. Bound remaining duration by 37 turns (72 total pips). Use 24-byte fields, 81,785,184 bytes total. Budget three minutes under 600 MiB plus 50 MB archive. Recheck all of the cubeless components against the earlier exact win6 probabilities.

## 03:44 · Optional table-based opponent

Compare 3,407,716 GNU table entries with exact cubeful fields and all 851,929 cubeless entries against win6. Then compute exact best responses to a fixed proxy that minimizes the GNU cubeless successor value on every checker decision and breaks ties by the local pip ranking. Evaluate 17,890,509 unordered decisions via paired DAG dynamic programming. Budget five minutes and 700 MiB. This is a proxy policy benchmark. Full GNU search behavior can differ.

## 03:45 · Race archiving and six-by-six verification

All 10,477,351 four-left records round-tripped. The archive is 199,570,788 bytes in ten Git parts, down from 1,341,100,928 bytes. Encoder 143.216 s, decoder 33.362 s. Replay digest and direct comparison succeeded. Independently checked all 3,407,716 exact fields for six left at home in 4.485 s following a 21.623 s solve. All 851,929 cubeless values equal the earlier win6 table after conversion. GNU table comparison under review. The 10-left centered home pilot also passed (width 26/16,383).

## 03:46 · All owned home contexts independently checked

2,944,473,169 live pairs and 5,888,946,338 owned fields. Both verifier passes succeeded with upper-minus-lower at most 40/16,383. Solver wall 324.105 s, CPU 904.483 s, 14,746,176 KiB peak. Replay wall 308.416 s, CPU 688.745 s, 14,637,728 KiB peak. On the DAG each pre-roll interval directly certifies policies, including redoubles. No offer is allowed when the opponent owns the cube.

Use the verified ownership matrix as a boundary for a centered ordinary pass and then a separate Jacoby pass. 5,889,163,392 bytes for a temporary upper array in shared RAM and 2.95 GB anonymous gap space, with file-backed ownership data. Keep only a checked lossless copy in persistent storage. At most 3 threads, allow an hour for generation and checking per variant, accounting for paging. At n=10 a 128 MB ordinary center matrix compressed to 69,708,306 bytes, projecting about 3.2 GB compressed at n=15.

## 03:48 · GNU external baseline

Two independent side orderings agreed with GNU's own bearoffdump on 923 sample pairs. Comparing the raw centered field directly to the optimal pre-roll value initially produced a spurious half-point discrepancy. Applying the current offer at comparison time resolves it. Largest empirical discrepancy across fields 0.00019820 signed points. The defined table-only proxy disagrees strictly with exact checker play on seven unordered decisions out of 17,890,509, all involving the same two successor comparisons. The worst exact best-response loss with the proxy on roll is 2035/816293376 in win probability. The repeated decision and conventions are detailed in [literature.md](literature.md). This is an external benchmark and does not adjudicate GNU's full search.

## 03:51 · Modulo-three potential

Instead of even moves use threes and sixes. The bar belongs to residue class one. Opponents hit from that class are in class zero. A class-zero checker needs an increasing margin against hits resetting a class-one checker. Class two is complementary to itself. A new table of integer weights has maximum 44 per checker, down from 90. Lean verified the decreases (including hits) and forcing in 2,651 turns. This supersedes the earlier 5,411 figure. Rebuild the full contraction, policy and approximation chain next.

## 03:53 · Improved stopping constants integrated

A full Lake rebuild succeeded with the 2,651-turn forced block and probability 36^−2651. The paper version uses ordered-roll classes and gives 2,649 turns with probability at least 36^−9 108^−1320. Both are uniform and neither makes full state enumeration feasible. Next attempt a rationality theorem by projecting the frozen greedy Bellman equations onto the rational scalars, avoiding a formal determinant bound. Then use a decidable rational certificate search to obtain a terminating specification-level algorithm.

## 03:58 · Rationality and an exact total search

The integrated Lean build accepted [Rational](../DoubleSix/Rational.lean), [Enumerate](../DoubleSix/Enumerate.lean) and [Exact](../DoubleSix/Exact.lean). Freeze a greedy pair, project its linear equations onto ℚ, then use the uniqueness of that pair's value. The projection need not preserve order. Completeness of an enumeration of rational vectors over all valid live unlocked boards now supplies a witness to Nat.find. The computable functions solve, matchSolve and start are proved correct for arbitrary finite caps and fixed match lengths in the model. All three exactness theorems print only propext, Classical.choice and Quot.sound. No full-board numerical instance was attempted. The generator examines ordered checker slots even before enumerating rational vectors. Do not evaluate it on this machine.

The ordinary center generator has reported 2,944,473,169 fields at width 40/16,383. Independent verification in progress.

## 04:02 · Pure choices and the unbounded security problem

The full Lean build identifies rational checker plays and pre-roll and response choices with the real selectors, including tie conventions. The codec now supports modular difference streams and random queries. Plain, delta, irregular tile, signed wraparound, damaged index and out-of-range tests passed.

A different proof is possible for the normalized money game. Iterate from the worst and best trivial payoffs for a fixed player. Stop offering and refuse all offers when the horizon expires. This gives security bounds against every opponent at each finite iterate. Opposing players can each choose their own finite horizon. Even if only one does so, the resulting stake stays bounded. The extrema of the normalized fixed-point equations should equal the lower and upper values of the game on the union of strategies with a personal offer limit. Need to prove this and independently replay the iteration. The existing stationary-policy pair and rank checks alone do not certify that the initial ±3 box reaches the reported interval.

Budget for independent initialization replay on the 7,953,353-state contact game, 172 sweeps, 2^−28 units, about 5 GiB and 10–30 minutes at three CPU threads. Use pilot sizes 1 and 2 first. Test for a common strict contraction on the remaining action sets using a weighted norm, allowing additional 100 sweeps, before drawing conclusions about exact uniqueness.

## 04:04 · Center verified and Jacoby in progress

Ordinary center solve 618.910 s wall, 1,385.195 s CPU. Two-pass independent check 408.086 s wall, 861.029 s CPU. All 2,944,473,169 fields verified with width ≤40/16,383. Peak mapped resident set reported as 16,534,932 KiB for the audit. Lossless 3,111,536,909-byte archive independently decoded twice, matching original bytes and digest. Temporary raw copy retired. Jacoby computation launched on the same ownership boundary.

The independent finite-cutoff pilots matched all four fields for every position at 33 and 119 turns respectively. An initial test incorrectly included a timing footer in the turn count. Both 34 and 120 were rejected as required. The corrected counts come from the recorded step numbers.

## 04:10 · Extremal normalized equations

[Unlimited cube analysis](unlimited.md) and Lean union_values establish that the least and greatest normalized fixed points equal the supremum and infimum respectively over games in which only one player is subject to an offer limit. The identification with strategy classes is a mathematical argument using the proved finite-game statements. This is a distinct criterion from assigning a real expectation to all strategies, which is impossible under the ordinary money rule. Equality of these two extrema in full backgammon is unknown. A three-solution coin example demonstrates that uniform stopping alone does not guarantee equality.

Next test rationality of both extrema without assuming a nonsingular frozen pair. Perturb a fixed point towards and away from its ℚ-linear projection for arbitrarily small real step sizes. All finitely many order comparisons should be unchanged near zero, including ties. Any nonzero perturbation is incompatible with extremality.

## 04:12 · Rational extrema

Lean accepted [Germ.rational_extrema](../DoubleSix/Germ.lean). An ℚ-linear projection F does not preserve order, but the line from each number towards its projection preserves each of finitely many comparisons near parameter zero. Both signs of that parameter are allowed. This proves rationality of each extremal solution without a global contraction or an invertible frozen policy. The [paper algorithm](unlimited.md) based on rational polytope vertices is separate.

## 04:13 · Weighted norms in reduced checker games

A normalized fixed point in roller-relative signs can choose only certain children given the initial-box replay. For each child still competitive take the worst possible continuation weight, allowing both roll and accepted-double comparisons wherever unresolved. Integer superharmonic weights with a strict unit margin were found and independently checked at n=1 and n=2. Peaks 17 and 43. This proves the two unilateral-limit values agree on these entire games. Plan the same test at n=3 after the big RAM job. Generic proof and verifier documentation to follow.

For one checker the new uniqueness certificate makes a verified exact rational fixed vector useful. Extend renewal elimination to 100 bar variables across the four cube rights. After an accepted offer, evaluate the other-owned checker policy with twice the row weights. Allow a minute on one CPU, 0.2 GiB for solving and exact reconstruction. Neither policy iteration nor a numerical equality alone is proof.

## 04:19 · Exact one-man unlimited-cube security

The first proposed policy passed exact rational checking, maximum denominator 1,087 bits. Independent replay of all 2,404 values and 86,544 ordered checker decisions took 1.000 s, 33,108 KiB peak. A checked unilateral expected-final-stake barrier has maximum 30 for either owned right. Hence either prescribed policy is safe against unrestricted deviations. This statement is stronger than the conditional stationary-policy certificate for n=2 and n=3. [Details](unlimited.md).

Separate inquiry into worst-case expected stake under arbitrary play showed fast growth numerically even with only one checker. A constructive explanation is underway. A small integer subsolution on a support of 305 states was found, with double ones reserved as a deterministic exit signal. Independently replayed in Python for one original checker and the last one of fifteen. A 32-turn prefix reaches (bar,6) with both having fourteen off. Lean accepted this prefix. The initial attempt to validate all rows in one kernel term used nearly 5 GiB while a large table was also being audited, so that attempt was stopped. Split into per-row theorems.

## 04:23 · Deterministic last-checker witness

Lean accepted the [positive-transition and reserved exit proofs](../DoubleSix/LastLegal.lean) for every off padding, the weight inequality for all states, growth for all n, and unboundedness of the two numerical subsequences. Standalone LastMatrix check 105.384 s wall, 2,205,376 KiB peak, with no native_decide. The original exploratory strategy used an extra randomized pass probability. Reserving double ones as an exit signal instead gives a pure strategy and a smaller five-unit certificate. Every term on each parity contributes at least w/90 in expectation conditional on reaching its seed. The mathematical mapping to disjoint event probabilities is described in [last-checker.md](last-checker.md).

## 04:25 · All four money fields on the full homes

Jacoby generation 570.802 s wall and 1,347.199 s CPU. Independent audit 608.912 s wall, 899.793 s CPU, peak 13,820,464 KiB. Both passes clean and maximum width again 40/16,383. Together with owned and ordinary center, all 11,777,892,676 live money fields are enclosed. The difference archive relative to ordinary center is only 41,186,192 bytes for 5,889,163,392 raw bytes. A full comparison and a separate digest decode passed. Temporary shared-memory original retired after verification. Packing the owners for persistent storage next.

The full Lean build through LastSeries passed. The contact weight and cutoff pilots were checked using distinct move-generation code. Next rerun the 172-turn certificate from the initial box for Hypergammon (approximately 4–6 GiB) and try the local weight proof. Two smaller checker counts passed. The success of the three-checker proof is not assumed.

### Cross-check plan, 04:31 UTC

The exact six-left and full fifteen-checker certificates share 851,929 live pairs. Independently translate the board indices, reconstruct lower bounds from the full matrices, then compare each of five fields by integer cross-multiplication. Estimate one core, 0.6 GiB RAM, no additional matrix on disk, roughly 1–5 minutes. Reuse the compressed matrices as a test of their seekable format. Three cores remain assigned to the Hypergammon cutoff replay.

### 04:32 · Exact overlap, count correction and working paper

Every one of 4,259,645 interval inclusions passed in the [overlap check](../benchmarks/cube-overlap.txt). Elapsed 29.121 s. Jacoby differences all zero as required. Added batched random access with tests. All four packed home matrices retained, including the public delta. The [placement count](../benchmarks/counts.csv) now subtracts the 39,366 mutually locked 15-man layouts to describe the exact static domain used by the model. This gives 18,528,583,971,150,433,019 live unlocked boards with a specified roller. No reachability lower bound is inferred. Wrote and compiled a working paper covering stopping, unlimited stakes, the two limits, the small counterexample and the numerical work.

## 04:36 · Lossless reduction in the exact solver

Lean checked Symmetry.layer, Symmetry.extremes, Canonical.key, Canonical.no_duplicates, Canonical.contains, Compact.sound and Compact.succeeds. The last module implements total exact money and fixed match-score layer algorithms over sorted keys, with opposite-point exclusions during coordinate generation. In particular no optimality comparisons are lost by ignoring the order of slots. This changes ordered-board generation from 26^30 pairs to a placement count of order 10^19. Rational candidate search remains infeasible. Integrated Lake build passed through Compact. GitHub's temporary 401 on regular pushes was recovered using the GitHub connector with an equal tree, checked after fetching. The command-line connection then recovered.

### Next computation

Apply the same normalized-cube verification pipeline to the last three active checkers of the standard fifteen. Both sides have borne off, so all three terminal levels are signed singles. This changes the boundary, policies and values. Use the existing 106,552-board n=2 case as a pilot. Estimated 1 core for under 40 seconds and 0.2 GiB, then 3 cores for 25–50 minutes across the n=3 pipeline, about 5 GiB working RAM and 2 GB extra scratch with raw copies. Include a separate finite-horizon computation, weight search and independent replay. Before those runs, verify the original-boundary Hypergammon experiment.

## 04:38 · Player exchange, pilot and Hypergammon cutoff

Lean accepted the value equation under exchange of fixed player identities, including cube rights, away scores, Crawford status, and opening dice. A fresh equal-score game at every match length has signed equilibrium value exactly zero and match-win probability exactly one half. This familiar symmetry gives a computable exact starting scalar, independently of whether the intractable search is run. Opening moves remain unknown. The proof includes the symmetry of the conditional opening law on 30 ordered outcomes.

The two-active-checker money pilot succeeded at 120 turns, width 126/2²⁸ and contraction weight peak 36. All 106,552 placements passed the three checks. Original-count Hypergammon cutoff matched the entire table at turn 172, taking 719.886 s and 4,211,976 KiB. The reported width is 122/2²⁸. Thus even without the forthcoming uniqueness calculation there are unconditional time-dependent strategies. The previous-turn array is scratch for policy extraction.

### 04:39 · Distinguishing moves inside a rigorous interval

A narrow cubeless interval proves the exact optimal move whenever its upper endpoint in opponent signs is at most every other lower endpoint. The remaining decisions need separate equality or strict-order proofs. First count them for both contact scoring conventions. Enumerate successors without retaining the graph. One CPU for up to four minutes per 3-checker chart, up to 0.5 GiB RAM, 344 MB decompressed input. Exact evaluation on small descendant subgraphs may then settle apparent ties.

### 04:41 · Exact comparisons through sparse overrides

The two-checker pass found 26,374 unresolved roll decisions but only 1,988 distinct comparison pairs. Six contact comparisons involve a barred roller against a pair on the ace point. Test exact lifting of just the relevant children and their retained dependencies. Compute on grid 36^80 using eight checked limbs, shifted by three to be nonnegative. Tightening an independently verified enclosure preserves all unmodified rows' inequalities. For each replaced row require a verified point interval, checked against the tightened children. Estimate 0.1 GiB and a few seconds for the two-checker pilot, 1–3 GiB and minutes at n=3 if reachable subgraphs are not too large. Do not assign a rational approximation to a cyclic unresolved subgraph.

All 80,263 distinct Hypergammon comparisons have candidate exact equalities, with just 70,693 sharpened rows. The DFS never needed more than three uncached parent levels in the run. A grid of 2^56×36^10 can represent the resulting values. Recheck every move using an independent C++ walker on count vectors with signed 128-bit arithmetic, including root and adjusted equations. Allow 0.4 GiB, up to three minutes per chart on one or two cores. Coverage target 167,020,413 unordered dice decisions per three-checker chart. No claim of full policy optimality until the independent scan passes.

## 04:43 · Hypergammon normalized values are unique

The owned-state contraction test succeeded. The independent [scan](../benchmarks/check-weight3.txt) verified 7,953,353 boards, 15,162,985 branches, peak 72 and minimum slack one full unit. Both centered values follow from stopping with fixed ownership continuation. Together with the independent 172-turn cutoff replay this proves equality of both normalized limits and gives rational values in the stated intervals. It does not define expected payoff for an arbitrary unbounded profile. A further consequence under investigation is to follow a stationary policy until a provably excluded move, then switch to a finite-horizon policy.

## 04:45 · Exact checker-play policy certificates

Every independent scan passed with zero errors. For cubeless Hypergammon, all 286,320,708 ordered decisions now have an exactly optimal selector, including the 742,040 unordered rolls where the intervals had overlapped. The 70,693 sharpened rows cost only 212,444 additional bytes. For the standard last-three game at single scoring 63,559 sharpened rows cost 209,548 bytes. Exact policies for one and two original checkers passed as well. [Proof, limitations and reproduction](exact-play.md). The signed value tables outside the sharpened rows are still rigorous intervals. Integrated Lean verified the abstract sparse inequalities and action-optimality test. The full numerical checks require ordinary native execution.

### 04:46 · Planning exact money choices

Use the old 2^28 enclosure to discard any successor proved inferior under all four future rights. Keep the union of the survivors. Refine pre-roll intervals on a 2^56 grid by exact outward arithmetic. A fresh validator must include every original legal play when it checks the result. Estimate below 0.2 GiB and 15 s for a one-core two-checker pilot. A three-checker run needs approximately 1.4 GB of values plus 1–3 GB of pruned edges and up to 1.4 GB of disk for atomic replacement. Allow 10–35 minutes depending on parallelism. Use the time between runs to identify potential exact ties before proposing further compression.

At n=2 both variants refined in below three seconds, peaks about 31 MiB and widths 126 or 119 over 2^56. Starting the n=3 Hypergammon pass with one core alongside the three-core late-game job. Its raw file needs 686,859,264 bytes. Include a second file at checkpoint replacement. Expected size for both jobs together stays within the available disk, with old scratch files safe to remove after comparison.

The first trial of the n=2 cube-equality producer rejected its own reconstruction outside the original game box. The comparison 36 min(S,2 L₀) can be as low as −216 S under gammons and backgammons, outside int64 at S=2^56. Changed this comparison to signed 128-bit arithmetic. The interval generator computes 2× the already divided roll, so it does not use this product.

### 04:49 · Early cube refinements

After widening the comparison, 315 pairs in original n=2 and 93 pairs in late n=2 lacked certificates on the initial pass. Many intervals touched one unit from the wrong side by one grid step. Whenever the roller has borne off, its lower bound is at least −1 by never offering and passing. When the other side has borne off the symmetric upper bound is 1. At the centered Jacoby right both bounds apply without a bear-off. Intersect these exact constraints before looking for ties. In a separate late pair the two rolls of interest are different doubles, but every nonconstant successor term agrees. Investigate symbolic cancellation there.

### 04:51 · A safeguard for exact policies against arbitrary opponents

The independent 2-checker scans passed both money charts at grid 2^56, including three symbolic row identities. Develop a broader retention test on the coarse 2^28 grid allowing a margin of 256 units. If it passes, every excluded decision forfeits more than twice the full width of the known finite-cutoff strategy. The loss can fund a permanent switch to that strategy after the offending turn. The new weight certificate can give an integrable exact policy while the opponent follows arbitrary strategies. Budget less than 0.2 GiB and 20 seconds for two-checker trials. At three checkers allow 2 GiB and 4–10 minutes, reusing the existing reconstruction.

### 04:54 · Guarded play at one and two checkers

The margin 256 weight checks passed on both variants at n=1,2. An independent checker certified all decisions on the finer 2^56 boxes. For each n=2 chart there are 15,343,488 ordered checker actions selected, 319,656 offer decisions, and 106,552 distinct response decisions. The late chart required three affine identities. The original and late charts respectively have peak widths 126/2^56 and 119/2^56. All four precise archives decoded bit-for-bit. Lean accepted the summability and limiting security lemma from aggregate drift, bounded fallback and gain assumptions.

For three original checkers the earlier weight vector does not work at the new margin. The [first trial](../benchmarks/try-broad-live3.txt) has minimum slack −1514/36 when 12 additional branches are allowed, despite passing the original narrower test. Regenerating weights on the enlarged graph. The last-three standard chart reached width 125/2^28 at 167 turns. Its independent cutoff is in progress.

### 04:56 · Standard match subgames

From every last-three position with singles only, the cubeless solved checker policy also suffices at one-away all, in Crawford games, and after a take at two-away versus one-away. In the centered post-Crawford two-away game the trailer can always double for min(0,v) in roller signs. The leader on roll optimizes the positive part of each rolled cubeless advantage. Verify separately the legal trailer decision to roll instead of offering, since it changes the objective. Estimate two new independent graph passes on the 7.95 million boards, one CPU, 0.7 GiB RAM, 4–10 minutes with current concurrent experiments. No new full matrix on disk.

## 04:58 · An exact standard-match doubling rule, all checker counts

Lean accepted [always_double](../DoubleSix/Post.lean) for every live standard fifteen-checker position where both sides have borne off, with the trailer two away, opponent one away, post-Crawford, and a centered cube. The trailer can always double. The old-stake pass leaves a fresh tie, value zero. Taking makes the remainder decisive. Induction on Bellman iteration bounds the centered value above by both zero and the accepted value, and the offer attains the smaller of them. The theorem is valid with arbitrary hits and re-entry. It makes no statement about positions with gammons still possible.

## 05:00 · Closed match subgames

Lean accepted the affine comparison principle on the two-borne-off region, the one-away all identity, the Crawford formula (s−1)/2 for the player two away at 2–1 away, and the post-Crawford formula min(0,s) with the trailer on roll. Here s is the signed winning value of a single decisive game in trailer signs. A first trial used left addition rather than right addition in a monotonicity step, corrected before integration. Exact values of later openings drop out by equal-score symmetry.

## 05:03 · Endgame match ties and an enlarged set of admissible actions

The first [post-Crawford test](../benchmarks/post-initial.txt) separated all 7,953,353 take/pass decisions. The leader takes on 2,581,210 boards and passes on 5,372,143. The off-equilibrium trailer checker test left 831 distinct pairs. A Python pilot resolved all 831 by expressing 36 times the signed value on the leader's turn as a sum of positive parts or as 36 times the unclipped value plus negative-part corrections. Full independent replay in progress. No new points need be stored.

The enlarged three-man Hypergammon retention graph [passed](../benchmarks/check-broad-live3.txt) with regenerated weights, maximum 72 and minimum slack exactly 1. Planned high-precision verification for each three-man chart after refinement uses two graph scans, 2 GiB per process and an estimated 3–10 CPU minutes in total. Budget 0.7 GB raw precise bounds, up to 0.3 GB sparse data, 0.2 GB compressed deltas per chart. Budget another 4.5 GiB working memory and 10–30 wall minutes for the late-game fine iteration, 2 GiB and 200–500 CPU seconds for the associated enlarged weights and check. Run with limited parallelism and stagger memory-heavy phases.

## 05:09 · All post-Crawford checker choices closed, up to three left

The independent [replay](../benchmarks/post-certified.txt) passed. It resolved 831 pairs by symbolic identities across 286,320,708 ordered post-roll decisions following an unused trailer offer opportunity. No further table was needed. Signed width at most 91/2⁵⁶ before the dice conditional on this choice. [Subgame documentation](late-match.md) separates the formal score theorems, numerical checks and value of the continuation at a tied fresh opening.

## 05:11 · An exact finite decision procedure for unlimited-cube extremal solutions

Lean accepted strict witness existence for continuous monotone maps with a lower barrier, a segment comparison principle, the executable rational branch test, a compilation theorem from the full game and a sound, complete search. [Extremal.solves and Extremal.decides](../DoubleSix/Extremal.lean) cover the standard full board with Jacoby either enabled or disabled. This bypasses vertex enumeration or quantifier elimination in the proof of computability. The table search is infeasible at full size. The comparison of the two tables has **not** been run. The unrestricted product of strategies still fails the ordinary expectation test. Initial Lean failures with order-instance inference and iterated functions were resolved. The late-game 167-turn independent cutoff matched; temporary previous-horizon files were removed to make room for the fine computation.

## 05:19 · All Hypergammon unlimited-cube decisions

The new [independent replay](../benchmarks/check-fine-live3.txt) passed with no unresolved checker, cube, response or enclosure errors. It checked 1,145,282,832 ordered checker choices and 23,860,059 cube decisions. The response comparison has 7,953,353 distinct inputs. Exact choices and bounded fallback [verified as described here](safe-money.md). The largest pre-roll width is 122/2⁵⁶ per stake. From the initial 2,425,630 unordered overlapping choices, 204,734 sparse point corrections left 884 different comparisons. Independent affine cancellation closed them all. The incremental archive roundtripped bit-for-bit, including points and enlarged weights. The Python policy was queried at Jacoby center with 15,17,24 against 13,13,23, 4-2 and chose 17/13 15/13.

## 05:20 · Attainment of the lower and upper money guarantees

Lean accepted a rational policy compiler for the two normalized extremal solutions. A stricter gate test separates an opponent's strictly inferior branch from the fallback guarantee. A common choice at both vectors preserves exactness and gives strict drift of residual stake. The [weighted tree proof](../DoubleSix/Attainment.lean) allows an arbitrary mixture of responses at any history. Both terminal series converge absolutely with a common bound. [Geometric](../DoubleSix/Geometric.lean) gives a uniform geometric tail. The [paper argument](attainment.md) identifies the optimized safe-class values, deduces a moment of order greater than one and records what the Lean model leaves external. No equality between the two values was assumed. The compiler and full table search have theoretical rather than practical complexity.

## 05:21 · Standard last-three unlimited-money coarse certificate

All four streams regenerated and matched bit-for-bit. Independent checks passed. [Settled values](unlimited.md) under personal limits are unique with width at most 125/2²⁸. The larger margin retained 32 more branches and still satisfied strict drift with peak 65. The fine calculation remains active. Previous-horizon buffers can be reconstructed with the cutoff checker.

## 05:21 · Reduced-board plan

Evaluate a small contact domain independently, with an eight-point board, two original checkers per player, home width two and two fair two-sided dice. Start with both checkers on 7 and 8 (one at each distance). The upper bound before exclusion of overlaps is 54²=2,916 live pairs and 11,664 ordered-roll decisions. Use worst-choice drift to test stopping, high-precision iteration only as a policy proposal, sparse integer elimination for exact values, and complete rational comparison afterwards. Budget under 500 MiB and five CPU minutes for Python pilots, 2–4 GiB and a tentative 1–30 CPU minutes for Lean kernel replay, with small proof batches. A four-point version can isolate rule and solver issues before the larger check.

## 05:26 · Reduced checker games and cyclic verification

For two original checkers on four and eight points the [Python solver](../src/reduced.py) found exact rational values in both cubeless scoring modes, with 262 and 2,144 live states. Eight points required 393-bit and 405-bit common denominators. Integer elimination was sparse, at most 16,257 row products per accepted final system. Drift certificates propose worst-case expected lengths at most 14 and 200. Four-point kernel replay passed as a single theorem and then in smaller batches at lower peak memory. The eight-point row pilot used 1.3 GiB, motivating the split. Lean accepted the [legal endpoint characterization](../DoubleSix/ReducedSound.lean) and [arbitrary-strategy stopping theorem](../DoubleSix/ReducedPlay.lean) for valid certificates. Whole eight-point replay is in progress.

## 05:29 · Sparsity investigation

The exact reduced-board evaluation suggests checking how large a linear system remains after freezing a certified contact policy. Estimate at most 21 edges per live state, two adjacency arrays, explicit DFS stacks, label arrays and the table. For two original checkers allow 200 MiB, under ten seconds and an optional 9.4 MB edge file. For the 7.95 million live Hypergammon or last-three states allow 4 GiB and 2–5 CPU minutes each. Retain summary statistics before attempting any large rational elimination. State-space components here are specific to the chosen optimal policy, not the graph of all legal moves.

## 05:31 · Standard last-three money policies certified

Every checker selection and cube decision across the four fields [passed replay](../benchmarks/check-fine-late3.txt). There are 1,145,282,832 ordered decisions including two equivalent centers. The width is at most 117/2⁵⁶ per stake. Of the 1,286,557 unordered overlaps, the point file left 312 distinct comparisons, all exactly equal by affine expansion. The roughly 104 MB incremental chart was decoded and all three raw streams matched. Test query at 15,17,24 against 13,13,23 with an owned cube and roll 4-2 passed.

## 05:34 · Planning exact reconstruction for two original checkers

The [component census](../benchmarks/structure-contact2.txt) found 52,864 boards in the largest cyclic block. The sum of internal edges over cyclic blocks is 995,603. An initial backward-edge test incorrectly omitted [forced dances](../benchmarks/structure-dance.txt). A nondecreasing edge either hits (the new roller has a checker on the bar) or exchanges the two sides with no progress. Splitting these dependencies leaves a triangular system. Try removing redundant cut vertices by testing for a path back to each through the present acyclic remainder, with an independent topological sort afterward. Budget for 106,552 nodes and 2.05 million edges is under 200 MiB and a worst-case tens of billions of edge visits per order. Measure the residual size before any dense integer solve.

## 05:35 · Two-checker modular solver budget

An ascending total-pip deletion order retained 4,362 feedback variables. Priority is exact rational reconstruction for 106,552 pre-roll equities by fixing the certified cubeless policy. Build the Schur matrix over the prime 32,749 in column groups of 128, with at most 30 MiB workspace per worker and a 37 MiB dense triangular factor. About 10 billion propagation additions and at most 28 billion modular elimination updates precede any solves. At 19 million triangular terms and 4.5 million sparse terms per lifting step, try 512 digits before a longer run. Allow 600 MiB and 3 CPU minutes for the pilot. A Hadamard bound of 106,552 log₂(72) < 658,000 bits gives a conservative 88,000 digits for unique bounded rational recovery by projection, or 770 MB of raw digits. Expect much less. Reconstruction will be verified by exact integer equalities and independent legal moves. The [Hypergammon](../benchmarks/structure-contact3.txt) and [last-three](../benchmarks/structure-single3.txt) policies each have a cyclic component above 3.6 million boards. A dense treatment of even the roller-bar slice of that component exceeds 790 GiB at two bytes per entry. Do not attempt it here.

## 05:37 · Modular pilot

The [512-digit pilot](../benchmarks/pilot-system2.txt) used 183,004 KiB and 49.0 s wall time, including 40.9 s setup and no modular pivot swaps. Resume to 38,400 digits, approximately 11 minutes on one core after setup and 336 MB. This gives about 287,000 bits of denominator capacity with a safety margin for projection. Also regenerate the 2-left singles interval chart and measure its feedback cut, allowing 300 MiB and two CPU minutes.

## 05:38 · Standard two left

[Independent interval and move replay](../benchmarks/check-lift-single2.txt) passed every ordered decision, including 42,468 unordered comparisons with overlapping ranges. The [same cut heuristic](../benchmarks/feedback-single2.txt) retained 4,344 variables. Run the same modular evaluation with the singles-only right side. Budget a further 335 MB, below 300 MiB RAM and 12–20 minutes under contention. The first resumed ordinary run used only 3.9 seconds for setup with three OpenMP workers. The five-worker pilot was heavily penalized by synchronization and the shared CPU quota.

## 05:39 · Complete kernel replay of both reduced contact games

Lean 4.19 accepted [four](../benchmarks/replay-reduced1.txt) and [eight](../benchmarks/replay-reduced2.txt) points in 23.1 and 823.0 seconds. Peak eight-point replay RSS was 8,070,096 KiB. The [end-to-end results](../DoubleSix/ReducedResult.lean) for all positions and both scoring variants compiled against these full replays. The exact conditional opening theorem for ordinary eight-point play reports no axiom dependencies. The two strong results use propext, Classical.choice and Quot.sound. This connects the full domain and optimal actions, arbitrary mixed histories, uniform stopping and both deviation bounds in one formalization. The ordinary integrated Lake build is repeating these checks.

## 05:44 · Candidate rational scales and audit costs

Three projections from the two original checkers gave a 149,758-bit candidate common scale. For the last two the analogous candidate is 148,842 bits. Use the first 20,480 digits for deterministic recovery in both cases. Expect about 82 MB per feedback table and 1–3 minutes CPU to reconstruct each. Replaying all 106,552 boards in Python stores about 2.2 GB of integers per chart. Allow 3 GiB, one audit at a time and 1–4 CPU minutes each. Check the policies against a separate move generator by transmitting ordinal ranks. Keep the longer lifts to their specified checkpoints for a precision comparison. A successful modular reconstruction alone does not check any game value.

## 05:47 · Phase validation and exact ordinary contact replay

The previous Python constructor allowed inconsistent caller-supplied boards and responses to prohibited offers. It now checks occupancy, scoring, active versus terminal phase, current offers, and necessary preceding-redouble restrictions. The new opening symmetry, Crawford, dance, Jacoby, malformed state and modular arithmetic tests brought the suite to 15. The separate [exact audit](../benchmarks/check-system2.txt) for two original checkers checked 106,552 equations, 3,835,872 ordered decisions including 99,343 with an alternative exact optimum, and the entire prior interval chart. Its 149,758-bit scale demonstrates why even these small games merit compact certificates. The integrated Lean rebuild is separate and does not certify these large numbers.

## 05:48 · Exact standard endgames

[Standard last-two audit](../benchmarks/check-system-single2.txt) also passed. The common scale has 148,842 bits, 4,344 of the 106,552 numerators suffice and 168,274 of 3,835,872 ordered rolls have distinct tied optima. Endgame signed equity can be transformed to win probability by adding one and dividing by two. Including previously audited interval data for proposals does not make these new exact checks depend on its validity. The on-demand extractor for the ordinary 23,24 position with 3-1 matched the full verification export byte for byte, but required expanding 67,779 dependencies.

## 05:53 · Stronger forcing bound and a home-board storage experiment

[Stride](../DoubleSix/Stride.lean), [Tempo](../DoubleSix/Tempo.lean) and [Rapid](../DoubleSix/Rapid.lean) compiled directly. From any valid unlocked board with n ≤ 15 there is a contingent dice prescription guaranteeing completion in 92n turns. The prescription adapts to observed play. Adopt 1,380 as the full-game block size after integrated checks. Both 38,400-digit [extended projections](../benchmarks/confirm-denominators.txt) matched the certified denominators exactly.

A possible route to exact, full cubeless homes uses a cut in the checker dependency graph. In increasing side order i, compute values with i on roll against j≥i, then the reverse orientation for j>i. Keep only values of larger rollers against smaller opponents. When the largest parent of a smaller side has been processed, its whole column can be discarded. Estimate widths with the maximum possible remaining turns and powers of 2 and 3, plus sign and gammon. Profiling the 9.2 million edges and 54,264 sides should fit 500 MiB in 20 CPU seconds. A separate exact solve is conditional on the profile.

## 05:56 · Integrated 1,380-turn bound

The [integrated build](../benchmarks/lean.txt) passed the improved survival, contraction, saddle, approximation and exact-search development. The previous bound remains in the historical record. The [profile](../benchmarks/frontier.txt) estimates 14,825,356,452 data bytes for home values in pip order using variable numbers of 32-bit base-36⁶ limbs. Expect at most about 15.6 GB including graphs, page rounding and blocked work. Pilot n=6, 8, 10 before larger runs, with peaks below 600 MiB and 1–3 minutes for n=10 depending on limb comparisons. Collect every close comparison of distinct values before selecting an exception format. The MIT repository contains the exact feedback tables and the lifts are now fully reproducible, so discard only the redundant 669 MB modular scratch streams and their completion files.

## 05:59 · Gate for the exact full-home sweep

The [six-left sweep](../benchmarks/precise6.txt) matched all [851,929 earlier exact probabilities](../benchmarks/compare-precise.txt). An interrupted six-left run after side 501 resumed to the same full bytes and rejected an altered checkpoint. Neither eight nor ten left required a single correction at the proposed 61-bit grid. Ten left took 17.2 s, 279 MB. Proceed to the full ordinary cubeless six-point homes. The algorithm performs about 500 billion candidate reads and emits SHA-256 digests and exceptional decisions while discarding consumed columns. Budget 20–60 minutes using four cores, 15.6 GB peak, a checkpoint at side 512 of a few hundred MB and about 2 MB for row digests. Avoid other large jobs around the peak. A full dump of 48 bytes per value would be 141,334,712,112 bytes, so retain the reproducible stream representation. Independent second replay required.

## 06:11 · Separation and a finite-depth exact algorithm

All [separated races](separated.md), including non-home checker positions. Lean proved that the simple independent-side padded recursion gives exactly the legal endpoints. A decreasing clock gives a 65-turn home bound. Arbitrary history-dependent play has zero survival after the race horizon. Finite rational evaluation recovers the bounded game's real fixed point and the optimal action selectors. Full Lake build succeeded. No assertion of kernel replay of multi-billion-row C++ artifacts.

## 06:16 · Exact replay, precision test and query

The [exact checker](precise.md) passed every position at N=6,8,10. All strict child gaps in the projection at 36^11 were at least 1,451,188,224, 432,769,529 and 44,001,088 respectively. The [Lean residual and gap theorem](../DoubleSix/Grid.lean) establishes the sufficient precision criterion. Tests regenerate and restore two checkpoints, reject a damaged snapshot, row and extra ticket, compare cone queries with direct random-access values and test the higher-die rule on a gammon.

The full cubeless run is past its memory peak. On successful completion replay independently on four cores from the Python graph, hash f6b21bf3340360bdb5d07742846b49737cdb9021157b983ffccb66f070c7b128. Estimated 13.96 GB peak for 16-bit-digit columns plus about 1.3 GB for page tails, structures and working rows. Budget 25–60 minutes. Retain all commitments and query tools, without a raw full dump. No GPU.

## 06:17 · Cubeless all-home generation complete, replay pending

[Stage 1](../benchmarks/precise15-start.txt) and [restore through completion](../benchmarks/precise15.txt) computed 2,944,473,169 exact fields, 61,833,936,549 unordered checker decisions or 106,001,034,084 ordered decisions. No exceptional tickets. Wall 9.986 + 1,032.478 s, peak RSS 14,774,272 KiB. The [row digests](../certs/precise15.rows) are 1,736,416 bytes. Independent opposite-price replay started.

Next test exact cube compression rather than allocating a naive 59 GB four-field frontier. Plan N=6,8,10 using at most 1.6 GB RAM and two cores away from the audit peak. Measure the actual number of surviving radix digits, equalities and cash values. Allow up to 5 minutes at N=10, tens of MB of sample data. Also plan a streaming sweep for separated 24-point races at N=5 and N=6, budget to be estimated before full runs.

## 06:23 · Cube storage study

Correction to the pilot budget. The intentionally dense four-field profiler uses 136 bytes per retained cell and keeps already consumed prefixes. N=10 mode 0 peaked at 3,187,964 KiB, above the original 1.6 GB estimate. The independent home replay had enough headroom and stayed below the machine limit. In mode 0, per surviving pair at the midpoint, the two ownership fields require about 21.18 bytes even after removing zero digits. Test a second idea, retaining only offers that can matter later at a center. Scan the 9.98 GB of compressed original cube arrays, decode and compare all three raw digests. Additional memory about 150 MB, allow 2–4 minutes on a core. The 40-unit prior width suffices for this exploratory count.

## 06:28 · Plan for certifying all home cube decisions

The [storage profiles](../benchmarks/gauge.txt) rule out simple equality coding of the two rights as a full memory solution. At N=10, mode 0, only 0.12% of future rollers with the cube had equity exactly −1. A [fixed threshold](../benchmarks/cold.txt) also wastes space because traffic changes greatly during the run. A [dynamic farthest-next-use plan](../benchmarks/stripe-plan.txt) keeps 14.9 GB of payload in memory, requiring a peak 13.035 GB of raw evicted suffixes and 72.22 GB of raw writes. Packing is additional. Suffixes are hashed before eviction and checked after decoding.

All three previous cube digests matched. Of the live pairs [235,291,168 may require an exact offer price](../benchmarks/cash-count.txt) after separating guaranteed passes and irrelevant low offers using the previous 40/16383 bound. Include a further 1/64 margin for coding discarded offers with a one-byte upper bound. This [untrusted mask](../certs/filter15.bin) requests 263,302,203 literals. A second pass on both centers must check each omitted offer against **both** exact raw roll values. No bound from a predictor will be used to accept a decision.

## 06:37 · Exact cube arithmetic, verification pilots and open races

[Four-field output](../benchmarks/vault6.txt) exactly matched [every earlier six-left cube field](../benchmarks/compare-vault.txt), including both centers on all 851,929 boards. The second arithmetic implementation [verified all the commitments](../benchmarks/check-vault6.txt). For the three-original-checker home variant, Python Fractions with the full priority rules matched all 27,556 fields, ordinary and Jacoby. [Tests](../benchmarks/vault-tests.txt) passed two restorations with forced disk spills and rejected a false omission, corrupted digests and corrupted snapshots. An initial rejection test threw through an OpenMP worker and left its scratch directory. The producer now defers reporting a bad omission until after the parallel section.

The [unlimited race theorem](../DoubleSix/OpenRace.lean) proves uniqueness at every separated position, with executable rational decisions for all rights. The [two-stage proof](../DoubleSix/PriceBook.lean) proves invariance of owned terms, the shifted offer equation and the condition for rejecting a price. These proofs concern the mathematics and Lean operators. They do not certify C++ arithmetic or files.

Run a further stress test N=8 original men, including possible gammons, with a 40 MB active stripe budget and ≤300 MB of scratch, 9,012,004 pairs and two threads. Estimate 1–3 minutes for the four traversals. For the full cube, estimate 30–90 minutes per stage on four cores, two production and two validation stages. Reserve 15.1 GB for active payload and about 1.7 GB of memory for other use. Expected peak disk for compressed spills and the price book together 13–15 GB. Verified archived contact scratch mirrors by SHA-256 before retiring them. The coarse cubeless grid can be losslessly rematerialized from the signed-grid recurrence and both [raw](../certs/home.sha256) and [packed](../certs/packed.sha256) digests. Its new direct-to-codec path passed a bytewise N=8 test. Use that compact representation during the large run, then reconstitute the packed file and check it again.

## 06:39 · Stress replay

The [eight-original stress test](../benchmarks/vault8-stress.txt) passed all four exact field checks at 9,012,004 home pairs, with differing center prices at 905,615 positions. Identical offer-book bytes in both implementations. The integrated Lean build succeeded, including unlimited race uniqueness, action correctness, the shifted offer equation and skip proof.

## 06:46 · Complete cubeless home domain

[Independent exact arithmetic](../benchmarks/check-precise15.txt) confirmed all 2,944,473,169 live cubeless equities and audited 61,833,936,549 decision sets. Minimum strict projected gap 41,042, no exceptional tickets, 535,846,143 ties among distinct endpoints. [Proof of the conditional 48-bit bound](../DoubleSix/Grid48.lean) passed the integrated Lean build. The full audit relies on native computation. [One exact witness](../benchmarks/price-gap15.txt) has gap about 3.11817 × 10⁻¹³. A smaller-cone-first traversal reduced this witness to 711 stages and 449 MB of RAM.

Resumed the owned cube run at stage 256. Verified the packed coarse cubeless checksum and temporarily reclaimed the materialized grid after the exact replay completed. Regeneration and final digest check are pending. The compact commitments and all generators are in Git.

## 06:57 · Placement capacity and the previous turn

The [65-bit result](complexity.md) passed kernel checking. Every live, unlocked placement modulo checker permutations has a reversible static ID. The exact count exceeds 64-bit capacity. A single large kernel count check used almost 4 GB of RAM on two layers. Replaced it with small row checks, which reduced the measured peak. Delayed one proof while the page cache was busy and verified it after the count completed. The [previous-turn lemma](../DoubleSix/Previous.lean) then excluded 193,591,936,637,172,960 placements for any search starting at the opening. The two implemented ranks agreed with the [independent formula](../scripts/counts.py) at all 15 checker limits. The narrower mode fits 64 bits. The next proof step is to specialize the Lean integer-count checker and inverse to that mode as well.

## 07:06 · Larger exact races, resource gate

New [frontier planner](../src/race_plan.cpp) for the separated 24-point domain. The first estimate without the sharper cut was 16.83 GB for six-left payload before graph costs. At a cut i keep a column k≤i only through the largest opponent compatible with any unprocessed parent of k. Earlier parents have weakly larger compatibility sets. The [computed peak](../benchmarks/race-plan.txt) for six left is 13,583,320,368 bytes for the producer, 14,165,717,792 for a second implementation with twice the digit length. Reserve about 2 GB extra for graph, row buffers and page overhead. Four cores, no GPU, use sequential jobs. Plan 3–12 minutes per pass for five left, 30–120 minutes per pass for six left. Full wire dumps would cost 18.85 and 180.07 GB respectively. Use only stage commitments at those limits. A saved cut needs extra storage up to the resident payload. Seven left still needs 117.62 GB in the producer.

[Small reproduction](../benchmarks/compare-sweep3.txt) and [four-left reproduction](../benchmarks/compare-sweep4.txt) match every prior field under the new scale and ordering. [Two restarts](../benchmarks/race-restart.txt) matched an uninterrupted sweep and a corrupted frontier was rejected. Next, replay independently by maximizing the opponent's loss price on a separate trace graph. Defer the two large sweeps until sufficient memory is free.

## 07:11 · Both rank domains and the race storage invariant

[Integer table replay](../benchmarks/static-lean.txt) completed on both root flags using kernel reduction. The [64-bit index](../DoubleSix/Word64.lean) covers all continuing turns from a valid live unlocked position. It is injective up to checker permutation. The codomain has sufficient capacity, and fewer than 64 bits cannot index the whole widened search domain. The [window proof](../DoubleSix/Window.lean) verifies the retention, horizontal, vertical and discard invariants under the stated order and Bellman hypotheses. These modules passed a [joint build](../benchmarks/word64-lean.txt).

The second [race evaluator](../src/check_race_sweep.cpp) passed all three- and four-checker field checks. Found 10 and 31 exactly marginal take/pass decisions respectively. The [cone test](../benchmarks/race-cones.txt) agreed on values and every optimal trace at all rights for 16 three-left and three six-left positions, and rejected truncated, altered and extended commitments. The first CLI smoke test exposed a missing parse import, now corrected.

## 07:37 · Match layers and exact bounded-cube actions

[Score compiler, policy reader and proof](chapters.md) complete for both original and last-two money through a 64 cube with Jacoby on and off. The original two-checker five-point chart covers 104 contexts with 73 orientations. [All 398,930,688 contextual ordered checker decisions](../benchmarks/sharp-ch2match.txt) are covered, 280,018,656 after aliasing. Exact actions include redoubles, hypothetical replies and declining a double. Maximum probability interval width 127/2⁵⁷. Fresh three-away versus one-away after Crawford starts at about 43.9938521% from the two-checker opening. The [money replays](../benchmarks/sharp-ch2money.txt) and [last-two replays](../benchmarks/sharp-ch2late.txt) resolved every comparison. All three XZ archives were unpacked, checked by digest and independently audited.

The first implementation overwrote a terminal slot in the second orientation, allowing useless whole-range enclosures. The [oracle test](../benchmarks/chapter-oracle.txt) now requires narrow intervals as well as containment. Stale suffixes from an earlier run defeated a naive restart by file existence. A versioned plan and atomic prefix cursor fix that at the source. All 73 resumed tables matched the separately generated uninterrupted files. [Regression tests](../benchmarks/chapter-tests.txt) detect false awards, bad intervals and stale generations.

An attempt to express each ambiguous continuation as a polynomial in fresh values alone failed at cyclic rows. Subtracting two expansions and cancelling identical unexpanded leaves settled residual last-two ties. An initial five-point attempt left 40,071 failed comparisons, mostly delayed doubles. The new early-offer barriers permit an exact action proof by the accepted-game comparison. The final five-point replay accepted 15,834,495 identities and 47,475 dominance cases. Numerical checks use native programs. Next, extend to eleven points (573 orientations and 1.13 GB raw) and develop a Lean dominance theorem. For three checkers the three-point plan needs 19 orientations and about 3.26 GB raw storage, two copies of a 3.56 GB checker graph and working space. Defer until the home cube pass releases memory.

## 07:48 · Eleven-point chart, ownership premium and a uniqueness obstruction

[Exact two-checker match actions](chapters.md) passed through eleven points, including post-Crawford, centered, owned and accepted rights. At 710 contexts there are 75,651,920 contextual entries, or 61,054,296 after sharing. Maximum probability width 66/2⁵⁶. The [replay](../benchmarks/sharp-ch2eleven.txt) settled all 77,070,099 overlapping move tests and 264,288 offer tests, with no unsettled responses. [Opening table](../certs/ch2eleven/openings.csv) contains all 142 score and Crawford labels and both rational endpoints. The raw blocks were checked against their new manifest. The [accepted-game comparison](../DoubleSix/Dead.lean) passed Lean for the 15-checker game with its explicit award and offer hypotheses.

[Ownership comparison](obstruction.md) now bounds the difference between owners by half a stake for every real normalized solution. A second argument reduces possible nonuniqueness to a strict linear inequality involving two exit averages at a symmetric bar position. An early heuristic candidate is unreachable, proved with a stronger bar invariant. A replacement is reachable in [24 turns](../benchmarks/dance/prefix.txt). The [joint build](../benchmarks/lean.txt) passed the necessary uniqueness condition there. The four-ply numbers are a lead only. A proof would need certified exit values or a certified combination of the two averages. The whole normalized contact game with 15 checkers remains open.

## 07:51 · Owned price journal

[Ownership generation](../benchmarks/vault15-owned.txt) completed. The price journal uses 6,587,941,500 bytes, with 260,646,753 literal prices, 1,088,727,802 cash prices, 1,418,847,363 proposed skips and 176,251,251 lower clamps. Peak packed stripe spill was 10,429,861,664 bytes. Independent replay pending. Launch ordinary and Jacoby centers at 15.1 GB payload, expecting roughly 6 GB of additional temporary storage if equal-price packing resembles the stress run. Three temporary decompression copies and an uninterrupted-run replica were removed after SHA checks. Keep the score, race and vault commitments.

## 07:54 · Five left on 24 points

The [exact sweep](../benchmarks/sweep5.txt) and [independent loss-price replay](../benchmarks/check-sweep5.txt) matched all 523,562,524 fields at 130,890,631 separated live boards. Two threads each under other load, wall times 279.449 and 281.875 seconds respectively. Peak RSS 1,249,808 and 1,337,260 KiB. [Cone example](../benchmarks/sweep5-example.txt) returns double/pass and two equivalent plays on 6–3. Six left requires exclusive access to memory and is queued behind the exact cube stages.

For four-checker contact there are 339,136,154 live boards among 23,751² indexed pairs. A direct graph with one 32-bit child for each of only 21 dice classes would need at least 28.49 GB. Pilot an alternative that stores partial turns for the 3,276 opposing sides on the bar plus small tiles. Target working set 10,579,645,440 bytes for two 32-bit grids and 19 intermediate fields on 206 bar tiles and four work tiles. Check n=2,3 against exhaustive turn evaluation first. At n=5 this approach would exceed 420 GB. CPU vectorization only, no GPU.

## 08:11 · Factorized contact operators and a new Hypergammon replay

[Method, tests and wire format](factor.md). Storing X and 18 optimal single-die suffixes on opposing bar tiles suffices throughout a turn. All other opponents use worker scratch. At full precision, read an 8 by 8 block, retain the zero-step continuation and overwrite the transposed block. Equal live block sizes follow from symmetric disjointness. The principal allocation estimate for n=4 is 14,810,952,032 bytes on four threads at scale 2⁵⁶. A 32-bit pass can seed the high-precision grid. Reserve 2.26 GB per coarse file, 2.72 GB per wide file, and room for two successive files, a checkpoint, a partial save and tie analysis. Initial time estimate 10–35 s per coarse pass and 15–55 s per wide pass for n=4. Budget 150–240 iterations of each, then two independent verification scans. Four-checker exact actions remain an experiment. Hold for memory after the home cube computations.

[New Hypergammon replay](../benchmarks/policy-wide3.txt) certified 286,320,708 optimal ordered actions with widths ≤38/2⁵⁶. Producer 31.972+62.059 seconds and peak 250,400 KiB on the two-thread trial, with a separate final verification in 9.486 seconds. The previous method used 3,945,264 KiB for the graph and 804.456 seconds under different load. All 7,953,353 enclosures intersect the previous ones. The exact rational points [coincide on every corrected row](../benchmarks/factor-cross.txt). All 106,552 two-original-checker rows were also cross-checked. [Lean](../benchmarks/factor-lake.txt) proved suffix optimization, agreement of the packed recurrence, the bar and progress dependency, summary composition and the tie condition. This build targets the three new modules. C++ files and bitwise execution remain native evidence.

A first attempt treated shorter lists as if padded to four for ranking. The rank self-check rejected this. A regression harness also mistook exact zero for an unused slot and supplied zero as a live checker coordinate to the reference reader. Both were corrected. During the Lean proof a proposed tie rule by refined upper price and ID alone proved unsafe. [A two-option counterexample](../DoubleSix/Rival.lean) explains the failure. The chosen rule now compares refined upper, original upper, then ID. All affected replays passed after the change. The earlier graph certificate always used original upper and ID. No numerical inputs were changed.

## 08:27 · A finite certificate for infinitely many one-away scores

[Theory and commands](series.md). Budget for the original one-checker renewal search was under 150 scores at 2–4 seconds each, 150 MB RAM, 150 MB disk. The actual [prefix](../benchmarks/post-family1.txt) reached the invariant ratio test after 41, taking 100.780 seconds. There are 25 distinct tables occupying about 20 MiB. The independent [family verification](../benchmarks/check-post-family1.txt) used 82,940 KiB and 12.115 seconds, checking 151,452 pre-roll rows and 5,452,272 ordered rolls across finite and symbolic inputs. An initial generator wrote the tail array directly into the plan and log, then switched to the same content-addressing as the finite rows. The regenerated plan matched. A separate root search took 7.341 seconds. The [replay and corruption tests](../benchmarks/post-replay.txt) passed.

The decisive simplification was to retain the signed comparison vectors. A nonnegative six-term recurrence preserves every one of the 1,506 comparison inequalities once six successive windows pass. The policy works from score 33 instead of 42. An explicit strict reversal at (9,10) proves that this shared-policy threshold is minimal. Lean checked [the theorem](../DoubleSix/Stationary.lean) and abstract product and geometric bounds. The one-checker numerical proof uses separate Python re-enumeration. General score asymptotics and the two-away extension remain under investigation.

## 08:30 · All two-away scores for the one-original-checker game

The [new comparison](series.md#every-two-away-score-in-the-one-checker-game) gives exact equality with the one-away opening and centered values, while preserving the leader's extra offer option. The 12-point trailer award on the four cube required longer score lags. [Lean](../DoubleSix/Lagged.lean) now proves the preservation of linear inequalities for this extension. Budget 60 additional scores at roughly two seconds each, 150 MB RAM, 40 MB disk. [Generator](../benchmarks/second.txt) used 100.351 seconds and 47,244 KiB. [Independent checking](../benchmarks/check-second.txt) took 35.179 seconds and 103,708 KiB, including a recheck of the one-away family. This added 470 direct contexts, 282,470 pre-roll rows and 10,168,920 ordered rolls, followed by induction for all higher scores. From 33 through 60 every chosen decision is identical. [Score 61 testing](../benchmarks/second-test.txt) also compared two evaluation routes for the new layers. [One-million-away sample](../benchmarks/second-query.txt) used 1.696 seconds and 47,384 KiB.

## 08:37 · A sufficient root test for eventual stationarity

[Theorem and scope](stability.md). The one-checker price parameter has degree **exactly six**, proved by reduction modulo 59. [Exhaustive monic divisor check](../benchmarks/post-degree.txt) rejected 208,919 factors in 0.406 seconds using 8,448 KiB. The general root is now proved to exist in [Lean](../DoubleSix/Root.lean) from order, homogeneity and fairness. Given a finite response list with a positive one-point weight at every mass-one entry, the new Lean modules derive a positive common factor, a shrinking interval, and eventual validity of every supplied strict root comparison or coefficientwise tie. For a degree-six price parameter, equality of rational payoff forms at that parameter forces identity, so a single positive root one-point probability suffices. No numerical claim about these hypotheses at the standard opening.

## 08:49 · A 1,260-turn forcing block

A search over separate per-step bounds suggested that the 46-unit height in the earlier proof had little room for improvement. The obstruction disappears on counting certain hits over a whole mandatory turn. [The new argument](theory.md#grouping-hits-within-a-turn) reduces the maximal height to 42 per checker and proves completion in 84n ordinary turns for n≤15. [First Lean run](../benchmarks/faster-lean.txt). The full game, history and convergence proofs now use the smaller exponent 1,260 in the forced-event probability. The resulting numerical rate is still too slow for a practical full-board computation.

## 08:57 · Post-Crawford price polynomial and universal trailer offers

[Applied the six-term opening law](series.md#standard-fifteen-checker-theorems) to the actual 24-point opening, with no restriction on contact or gammons. All positive exponent caps give the same opening. The geometric bound and the existence of a nonnegative rational polynomial representation now have Lean proofs. A new [fixed-pair evaluation](../DoubleSix/Frozen.lean) uses repeated terminal repricing and uniqueness instead of storing an inverse matrix. [Leader-off formulas](late-match.md#any-trailer-score) cover all scores with one player one-away and the leader safe from gammons, independently of the trailer's borne-off count. [Integrated build](../benchmarks/lean.txt) with 1,656 jobs in 25.755 seconds incremental after the earlier full bound rebuild. No numerical coefficients or eventual common policy for the full game are inferred.

## 09:00 · Fifteen-checker exact production complete

[The two centers](../benchmarks/vault15-center.txt) finished in 4,159.260 seconds with 15,142,304 KiB peak RSS and 5,095,043,892 bytes of simultaneous spill data. The [stage digests](../certs/vault15.center.rows) record all 5,888,946,338 centered fields and the corresponding journal rows. Both generation passes completed. Independent verification is pending.

The journal was rehashed before removal. The verifier rebuilds its own version. Free disk after release was 15.07 GB. The owned producer's largest sampled live spill plus book size was 14.45 GB. Plan roughly 1–2 hours per independent replay pass at four threads and the same 15,100 MB internal cap. Retired regenerable local copies of the two-checker score files and two preliminary three-checker iterations to make room. Published hashes, compressed certificates and the high-precision charts remain available.

## 09:10 · Unconditional phase convergence for standard match play

[Result and full proof](periods.md). A binary antichain argument over six consecutive entries alone allows spurious periods including 5, 7 and 9. Two steps after a uniquely maximal fifth lag the ratio has to be attained by the newest entry. This gives another antichain constraint and removes all extraneous periods. The limit-set argument, the finite check on 16 bits and the application to the standard opening are all [proved in Lean](../DoubleSix/PostLimit.lean). [Incremental Lake build](../benchmarks/lean.txt) used 24.460 seconds and 1,861,484 KiB peak RSS. The [separate test](../benchmarks/period-masks.txt) took 2.168 seconds and 8,448 KiB. Every possible period divides twelve. In particular the twelve-score equity ratio has a limit determined by the price polynomial. Neither an actual period nor the full game's policy thresholds have been computed.

## 09:30 · Two variable match scores

[All-score bounds](strips.md) use an optimal one-away strategy as a simulation inside pre-Crawford play. A randomized response to a redouble ensures a positive lower increment even against a player suppressing ordinary wins. The standard game has the same exponential rate for any opposing distance sublinear in the first player's. The scalar inductions are checked in Lean. The game comparisons remain analytic.

For one original checker, the stronger [ten-opening bound](../benchmarks/strip-gate.txt) recovers the correct polynomial degree. An early attempt at score 12 failed on the 13-away board with distances 24 and 18. A start at 18 suffices. [Limiting policies and leading constants](strip-limits.md) now cover every fixed opposing distance and every fixed stake. The final comparison threshold for even opposing scores is 780 at two boards. This says nothing yet about how far away the first player must be. A floating-point experiment at three-away still had policy changes beyond 500. Next target is a quantitative certificate for that whole family.

Budget for seven charts of nine award columns was about a minute, 150 MB RAM and 30 MB of disk. [Generation](../benchmarks/profiles.txt) took 26.591 seconds at 62,612 KiB, [profile verification](../benchmarks/check-profiles.txt) 1.467 seconds, and [complete replay including both earlier families and tests](../benchmarks/check-strips.txt) 82.457 seconds at 103,696 KiB. [Example queries](../benchmarks/strip-query.txt). The profile and gate subclaims have executable checking. The limiting argument is on paper.

## 09:40 · Three-away pilot and forced recurrence theorem

A floating comparison suggested one three-away offer might change above 170,000. At each score the relevant cube contexts are center, both owners at two, both owners at four and the leader at eight, subject to the earlier score guards. Pilot 1,000 scores, six fields of 1,202 rows each, about 151 million roll classes per sweep, 80 fractional bits for the proposal. Candidate generation took 3.544 seconds for 267 changes including the initial policy. [Independent replay](../benchmarks/three-pilot.txt) used 70.005 seconds and 115,852 KiB to reconstruct 438 distinct context charts. All bar-return systems and conditional decisions checked. Some apparent close calls came from awards larger than the remaining match length. Direct rational arithmetic gave 1,977 exact equalities in the early scores.

Budget for 176,000 scores is 10–15 minutes of one CPU for the candidate, then 2–8 minutes for replay. Allow 500 MB RAM and 80 MB disk. No timing estimate serves as evidence of stability. The [forced recurrence theorem](../DoubleSix/Forced.lean) checks a sufficient condition for a finite proof of the tail. It allows signed comparisons at arbitrary positive lags, including offers and replies. It requires the proposed opening recurrence only when the comparisons pass and proves both conclusions together by induction. [Standalone Lean check](../benchmarks/forced.txt). The numerical three-away chart has not yet been verified beyond the pilot.

## 09:45 · Three-away complete for the one-original-checker game

[Result, proof and reproduction](third.md). At the same board (9,10) that determined 33 for the two earlier families, the final strict switch is now **173,637**. The gap is over 146,907 trillionths in exponentially normalized units. At (4,17) with the leader to roll, the leader's double turns into a roll at 30,088. On (4,22) the reply turns from pass to take at 45,961. [Rational margin audit](../benchmarks/three-witness.txt).

[Generation](../benchmarks/three.txt) through 176,000 took 434.798 seconds and 8,448 KiB plus a 1.850 second input pass. [Independent checking](../benchmarks/check-three.txt) took 95.527 seconds at 241,696 KiB. The 75,806-byte trace covers the equivalent of 1,269,299,980 pre-roll rows and 45,694,799,280 ordered conditional decisions in the finite prefix, and extends to infinitely many more by the forced recurrence. Reuse reduced the work to 668,312 actual rational board rows. The worst normalized opening interval width in verification was 148257561/2^192. The fast reader uses a coarser separate normalized index at 144 fractional bits. [Example results](../benchmarks/third-query.txt).

The first exact solve needed an extra factor for conditional non-bar rolls, independent of the denominator clearing the bar prices. Exact substitution caught the issue. The first index writer produced a literal escaped newline that the reader rejected. Corrected the writer and regenerated the index, with byte comparison in [the integrated run](../benchmarks/check-third.txt). The policy proof and the rational signs depend on the independently reconstructed tables and the stated algebra. Only the propagation lemma is in Lean for this three-away certificate.

## 09:58 · Four-away complete for one original checker

[Full result](fourth.md). A leader loss award of one point now leads to the three-away sequence, which has a nonzero residual under the common recurrence. Include that term in the second sign check. [Lean](../DoubleSix/Coupled.lean) verifies the resulting induction with arbitrarily many residuals, and [the four-away specialization](../DoubleSix/Fourth.lean) checks which extra Crawford price enters. [General](../benchmarks/coupled.txt) and [specific](../benchmarks/fourth-lean.txt) standalone kernel builds succeeded. The numerical work uses independent Python replay.

Same 176,000 score horizon as three-away. Budget up to 15 minutes of one CPU, 500 MB RAM and 100 MB working disk. [Proposal](../benchmarks/four.txt) used 349.162 s and 8,448 KiB after [2.713 s of input preparation](../benchmarks/four-basis.txt). [Joint replay](../benchmarks/check-four.txt) took 175.364 s at 361,076 KiB, checking the three-away layer again from the previous layers. The new 71,514-byte trace represents 1,269,299,980 finite pre-roll rows using 520,466 reconstructed rows. Width ≤257598530/2^192 in normalized units. [Strict signs](../benchmarks/four-witness.txt) show the last switch at 134,525, **earlier** than for three-away. An early version reused a local variable name for the preceding interval and the preceding score family. The full run caught this beyond the small pilot, and the replay was restarted with distinct names. [Reader tests](../benchmarks/fourth-test.txt), [examples](../benchmarks/fourth-query.txt) and [comparison to the earlier elementary bounds](../benchmarks/strip-fourth.txt). The next score adds new redouble rights at stake four.

## 10:13 · All standard match scores, including unknown opening prices

[Full statements and proof](point-prices.md). The [earlier score bounds](strips.md) now have Lean proofs from the actual standard game. The affine comparison across optimal responses uses a second scale on accepting a redouble, checked at every pertinent cube right. A sharper bound advances the lower series one point at a time. The key estimate first pays for four points using the intercept. Each extra four can then be covered by the larger exponent after accepting. [Full theorem](../DoubleSix/RaceFloor.lean). With \(p=1/t,\ a=(1-p^6)(1-p^2)/6\), the normalized lower bound is \(p^5/2\) times the truncated negative binomial sum at \(a\), through degree \(\lfloor(m-1)/6\rfloor\). The upper bound is the probability of getting \(n\) successes before \(m\) failures with success probability \(p\). No engine evaluation of \(p\) is assumed.

[Integer bounds](../DoubleSix/FairCount.lean) also give explicit numerical endpoints without \(p\) and without enumerating a single checker board. These are deliberately conservative. The [Python reader](../src/match_bounds.py) supports both orientations, exact powers-of-two denominators and a separately labeled hypothetical input interval. [Tests](../benchmarks/match-bounds-tests.txt) include 900 score pairs by independent binomial sums, reversal and tail checks. [Examples](../benchmarks/match-bounds.txt). The first integrated build took 51.549 s at 1,906,780 KiB and the [next integrated build](../benchmarks/lean.txt) including integer endpoints finished in 27.477 s at 1,904,072 KiB. An initial simultaneous test of a large import during the owned replay caused heavy paging. Terminated only that test and rebuilt as space freed. No proof relies on an unfinished build.

## 10:16 · Exact owned prices at all home-board pairs and a second reachable cube test

The [independent owned pass](../benchmarks/audit15-owned.txt) verified all 5,888,946,338 exact fields and reconstructed the [journal](../benchmarks/audit15-journal.txt) byte for byte. Duration 4,451.680 s on four available vCPUs, peak RSS 15,128,684 KiB, temporary spill peak 10,429,861,664 bytes, 6,587,941,500 journal bytes. Results include 25 exactly indifferent replies and 947,954,507 strictly preferred redoubles. [Format and replay](vault.md). The second audit began at 10:14:54 UTC with an estimated 70–100 minute budget and 5–7 GB extra spill space. It must validate every omitted offer in both centered contexts.

A 7,296-position GNU scan with 87,552 initial hints took 712.530 s including repeated process startup. Re-screened 48, 10 and 4 at increasing depths. [The new test](obstruction.md#a-second-reachable-test-with-a-larger-predicted-margin) has a predicted margin of 11.755, with no certified sign. The first reverse construction would have needed a move from 24 against a made 1. The successful prefix instead uses a double hit after a bar entry. Lean checks the [22-turn path and the necessary inequalities](../benchmarks/dance/middle-lean.txt). Unrestricted-cube uniqueness remains open at full size.

## 10:28 · Standard match monotonicity, reflected awards and integer score certificates

The [new score theorems](envelope.md) compare two live-cube games at once. In particular, needing fewer points is weakly better even when it removes a live offer. A second comparison against the score reversal bounds the opening using paired wins and losses with the same point award. A discrete maximum principle gives the general lower bound \(G(n,m)/2\), where \(G\) is a fair one-point series. An additional comparison uses the pass and take weighted together. All results include all positive cube exponent caps.

[Lean](../DoubleSix/ScoreTable.lean) checked integer witnesses for every positive score pair through 25-away. The [integrated build](../benchmarks/lean.txt) took 11.537 s with peak 2,428,780 KiB for this addition. [Independent replay](../benchmarks/score-table.txt) included 257 reflections and 190 affine claims, 122 with a strictly interior weight. At 17-away versus two-away the initial affine lower endpoint was \(2/131072\). The reflection check raised it to \(9/131072\). The [larger table](../certs/envelope251.txt.xz) was assigned a 200 MB memory budget, 50 MB disk and a few seconds. [Integer replay](../benchmarks/score251.txt) verified 63,001 pairs in 0.544 s. Only the smaller table was translated into Lean. A duplicate Lean filename initially shadowed an earlier namespace. Restored the original byte for byte, renamed the score module, and rebuilt the dependents. A negative-input test originally replaced a missing substring and ran on an unchanged certificate. Correcting the input made it exercise the intended rejection.

## 10:44 · Geometric comparison at proportional score deficits

[Paper argument](concentration.md) for exponential decay whenever the ratio of the two scores to go is bounded below by a constant greater than \((1+\sqrt{17})/4\). The ordinary one-point comparison alone is weak in this regime. Comparing equal stakes through several takes permits one to reduce a weight every other offer. Only one comparison at unequal stakes is needed at the last offer.

[Lean modules](../benchmarks/stake-plan.txt) prove the finite arithmetic and general parameter construction, the induction on the score given the single-game principle, and all 68 [integer witnesses](../certs/rates.txt) with 204 rows. The single-game comparison against actual board and cube decisions remains to be integrated into Lean. [Numerical examples](../benchmarks/rate-values.txt) have the same proviso. The LP search planned a few seconds of one core, under 100 MB memory and under 1 MB of data. It took 4.796 s with 61,792 KiB peak. Its initial scratch run had an extra variable in the objective vector. Removing the fixed initial column aligned the objective with the constraint matrix. [Independent replay](../benchmarks/check-rates.txt) used exact fractions and rejected corrupted weights, altered targets, and premature cutoffs.

The ongoing center-price replay keeps approximately 15.1 GB in use. Imports through the algebra modules fit. A trial import of the entire standard-score library caused over 10 GB of read traffic in 13 seconds, so I stopped the trial and deferred large imports. The audit is continuing uninterrupted.

## 10:59 · Tile lookups for the four-checker computation

Tested a shortcut using weighted averages of successive coarse endpoint candidates. On two original checkers it sometimes accelerated the process, but a 45% blend from steps 8 through 60 still left 10,797 violations at step 83. The [reproducible three-checker rejection](../benchmarks/reject-mix.txt) has 604,453 errors after the last unmodified step succeeds. Narrow endpoints alone are inadequate.

Instead changed work within each [checker calculation](factor.md#bar-lookups-and-rejected-acceleration). Planned under 700 MB peak for a synthetic four-checker sample and 300 MB for Hypergammon, with a few minutes of one core for a complete rerun. The [sample](../benchmarks/factor-probe.txt) used 602,412 KiB for 50,167,491 and 25,139,658 live pairs at the two precisions. Earlier scalar gathers under similar load took 7.998 s and 3.932 s within the two test loops. The new routine took 3.977 s and 3.349 s. [Both two-checker tests](../benchmarks/test-factor-fast.txt) passed. [Complete Hypergammon rerun](../benchmarks/faster3.txt) matched both endpoint grids bit for bit, including every tie certificate. One thread took 42.261 s and 88.047 s for the two phases, then 17.111 s for high-precision replay. Original and revised measurements ran concurrently with other computations.

The four-checker memory plans with four workers are 10,579,645,440 B and 14,810,952,032 B plus small data structures. Allow 7–25 s per coarse sweep for up to 260 sweeps and 12–45 s per wide sweep for approximately 230 sweeps, and several further scans for independent verification. A coarse checkpoint takes 2,257,295,104 B, a full one 2,713,089,296 B. Reuse space between phases and defer full runs until the home-board auditor exits.

## 11:04 · Working paper revision

Updated the [24-page paper](../paper/main.pdf) with the 1,260-turn argument, exact extremal certificates, safe attainment, the second reachable test of uniqueness, 64-bit and 65-bit placement domains, exact homes, five-left races, rational contact systems and sharper checker and cube policy certificates. Two successive builds under a fixed source date produced identical PDF bytes. No LaTeX warnings or overfull lines. The paper reports exact owned-cube and interval centered results pending the independent centered pass. Rechecked both federation PDFs and both rules pages in the local snapshot against the [manifest](../archive/sources.tsv).

## 11:19 · A sharp limit for paired stake comparisons

The [new construction and dual obstruction](split.md) are verified in Lean. They locate the exact threshold at \((44-9\sqrt{6})/20\) for the specified comparison grammar, allowing arbitrary finite depths and real weights. Applied to the standard game via the paper single-game argument they give exponential decay for every fixed lower score ratio above this number. The application in Lean still needs the single-game principle. No assertion of optimality among all strategies follows from this method's impossibility result.

The [numerical search](../benchmarks/split-search.txt) was budgeted for 30 s and 200 MB on one core. It took 18.244 s wall, 18.199 s CPU and 146,056 KiB peak. In exploratory LPs at depths 2 through 27, assigning pass weight at additional comparison steps gave no useful improvement. The new [87 records](../certs/split.txt) use 1,494 stake levels, maximum depth 184. [Lean kernel replay](../benchmarks/split-lean.txt) checked the rounded power bounds and all row inequalities. [Independent integer replay](../benchmarks/split-replay.txt) now covers 155 records, with seven tests including exact rational comparisons through depth nine. At 15,000 against 10,000 points to go, [the resulting bound](../benchmarks/split-bounds.txt) is below 0.000001229 subject to the same application.

## 11:25 · Standard play connected to the certificate language

[Lean proof](../DoubleSix/StakeMatch.lean) of the single-game principle and its consequences. Pairs of actual checker turns use identical legal endpoint sets, including reversed opening dice. The accepted-cube comparison respects compulsory rolling after a take and treats the missing offer at a sufficient stake. One invariant handles both ownership arrangements for all Bellman iterates. The 1,260-turn block contraction carries the comparison to the true match probability. The parameterized geometric theorem and all 155 numerical witnesses now apply to the full match model for every positive exponent cap. The [module logs](../benchmarks/stake-match.txt) include standard theorem dependencies. Importing the complete game library became feasible as the verifier's cache contracted. No native decision oracle is used.

## 11:32 · Critical ratio for matches and a four-checker run

The [critical-ratio theorem](frontier.md) applies to the actual full-board match. Consider the auxiliary game paying +j and −rj at the two kinds of award, with only the minimizing player subject to a personal limit. Its tests define a closed interval with a largest endpoint \(\rho\). For sufficient caps, \(14N F_k(n,m)\ge\rho m-n\) where \(N=\max(n,m)\). At every larger rational ratio, there is exponential decay with no additional constant. The key cases are an offer that would be redundant in the match and a potentially small opposing score that could disable a money-game offer. The first case is covered by taking in one game and rolling in the other. The second uses a previous numerical witness at all short scores. The [Lean proofs](../benchmarks/tilt-phase.txt) give \(1\le\rho<1.09773\) and the stronger non-strict quadratic bound. A finite normalized-equation reduction would also imply rationality, as argued in the note. The numerical endpoint remains unknown.

Launched the [four-original-checker](factor.md) calculation according to the earlier estimates at 11:31:54, following the decline in memory used by the home verifier. The first stage has a 260-step ceiling, a target width 64 in units of \(2^{-27}\) and recovery checkpoints every 35 steps. It must pass independent replay before refinement.

## 11:34 · All exact cube prices for standard six-point homes independently replayed

The [second audit](../benchmarks/audit15-center.txt) verified all 5,888,946,338 ordinary and Jacoby centered prices. Ordinary center has 1,014,581,164 strict offers, Jacoby center 1,014,705,444. The two values differ at 69,929,968 pairs. At 1,595,098,614 pairs the reader proved that both raw roll prices dominate the journal offer ceiling. The replay used 4,709.774 s wall, 10,580.844 s CPU and 15,130,432 KiB peak, with 5,095,043,892 bytes of peak spill files. Together the two cube replays covered 11,777,892,676 prices, with 424,004,136,336 ordered dice contributions counting multiplicities. The separate cubeless exact table also covers all 2,944,473,169 pairs.

Rechecked both full stage-digest files against the published versions and the 6,587,941,500-byte replay journal against the production SHA-256 digest. Retired the temporary replay journal after both passes completed. Regeneration uses the [recorded procedures](vault.md). The revised [24-page paper](../paper/main.pdf) now reports the exact four-field results, and two clean builds gave the same PDF bytes. These large arithmetic runs rely on native software. The Lean proofs of separated exact play and the offer comparison are separate.

## 11:40 · A rational boundary strictly inside the comparison threshold

[Eight further Lean modules](../benchmarks/tilt-rational.txt) replace the personal limits by a finite system of non-strict rational piecewise-linear inequalities. In particular the tilted opening values converge to the opening computed at the greatest fixed point in the six-unit box. A lower certificate may use any postfixed vector with a nonnegative opening. Existence and the rationality proofs use the greatest one. A simultaneous projection of state prices and loss multiplier preserves feasibility locally. This proves that the largest feasible multiplier is rational, with a rational table of witnesses. Equality at the quadratic threshold would give a rational square root of six. The [coprime argument](../DoubleSix/TiltStrict.lean) closes this last case, so the limiting threshold for the proof language is strictly higher than the actual critical ratio.

The criterion still needs a large finite computation to return the exact number. Next goal is an executable and verified algorithm for arbitrary finite rational piecewise-linear constraints of this kind, followed by small computational tests. Limiting to toy examples for execution is essential because enumerating all affine pieces even once can grow exponentially in gate count. The [first coarse four-checker checkpoint](factor.md) occupied 2,257,295,104 bytes at step 35. After the home audit exited, unshared coarse sweep times were approximately seven seconds.

## 11:48 · Executable exact algorithm for the critical ratio

A [verified symbolic elimination algorithm](elimination.md) now applies directly to the finite tilted game. A continuous piecewise-affine expression restricted to one variable agrees pointwise with one of finitely many lines. A greatest feasible coordinate must be a zero of a nonflat one. Substitution of all candidates into the full guarded expression gives exact projection. Back-substitution gives a rational witness. [The final theorem](../DoubleSix/TiltSolve.lean) verifies that the output is the true standard-game critical ratio with a full rational fixed-point table. The cost may grow by an exponential per eliminated variable. There is no standard-board run or numerical ratio.

The [toy execution](../benchmarks/elimination.txt) used 3.890 s wall, 3.124 s CPU and 1,912,600 KiB peak including compilation. The optimizer returned \(18/17\) and \(4/17\) on two necessary price constraints combined into one expression. The [six original equations](../DoubleSix/Coin.lean) all hold at the explicit witness. The normalized opening there is \(1/68\), but strictly above this multiplier all postfixed openings through multiplier 2 are at most \(-9/112\). This rules out a proposed continuity argument in general. Additional kernel tests covered an isolated feasible endpoint, a plateau and an empty sublevel set. The complete Lean build passed in 35.034 s with previously compiled dependencies.

## 11:56 · First full four-original-checker enclosure

The [coarse pair](factor.md#four-original-checkers) passed an independent all-board check after 162 iterations, including the exact update and both inequalities. Maximum signed width \(60/2^{27}\). The run took 1,299.114 s and replay 101.144 s. Checkpointed both grid digests, kept the last grid as input and retired the redundant coarse checkpoint and preceding grid after successful verification. The fine pass uses 230 additional updates from this endpoint, estimated 14.82 GB working storage and 8.14 GB disk for two endpoints and one recovery image. Allow 45–100 min for generation and a separate replay. Optimality of individual checker decisions remains to be checked.

## 12:02 · Quantitative standard match bounds through the critical ray

[Integrated biased race](critical-band.md). For \(r\le\rho\) in the admissible interval, \(p=r/(1+r)\), the sum of \(r\) times all race probabilities through the opposing score is a lower bound after division by \(14\max(n,m)\), for every sufficient cube cap. At the exact critical score this yields both a one-term binomial bound and the explicit \(\sqrt{m-1}/(56m)\) estimate. A finite diagonal argument gives the necessary inequality \(\rho(A-1)\le1-L\) on geometric bases, even with any fixed prefactor. Thus uniform geometric bounds exist at precisely the rational slopes strictly above \(\rho\).

The [kernel run](../benchmarks/lean.txt) covered all new results including [the Crawford boundary](../DoubleSix/TiltPost.lean). Full incremental rebuild 36.663 s after a 39.972 s build of the critical-score formula. [Integer calculator and separate tests](../benchmarks/critical.txt) passed. Examples assuming 21/20 are conditional. The critical ratio, exact behavior at it, and full standard score table are open.

## 12:08 · Product inequalities for standard scores

[Combined-score theorem](concatenation.md). All positive sufficient caps agree. A one-sided comparison also holds with just the opponent's distance covered by the first cap and the player's own distance covered by the second. The product of opening probabilities at two scores divided by two lower bounds the opening at the sum of scores. An auxiliary post-Crawford factor requires no division. [Lean rebuild](../benchmarks/add-match.txt) 24.073 s including the subadditive-sequence dependency. The next question is how to characterize exponential rates across all ratios by finite auxiliary games.

## 12:17 · One-game exponential tests

[Local and global comparisons](moments.md). Each pair \(A>1,0<L\le1\) passing a finite exponential test satisfies \(F(n,m)A^n L^m\le2\) and \(\rho(A-1)\le1-L\). Its admissible win bases are exactly \(1<A<t\) for the post-Crawford root. For \(A\) bounded away from one, a single finite exponent limit suffices for both local directions. The proof of that cutoff uses the smallest strictly positive cubeless win probability on a finite set and does not evaluate it. [Component builds](../benchmarks/exponential.txt) passed. Investigating whether these tests characterize the full decay rate at every ratio. The imported real logarithm dependency is building from source, with one process at a time, after the public cache host returned HTTP 403.

## 12:21 · Stabilization of the standard exponential tests

[Finite comparison](moments.md#stabilization). The whole sequence of personal-limit prices is nonincreasing in the limit. Past the large-cube threshold all prices are equal. The same threshold works uniformly over loss bases and over all larger win bases. Lean checked all three results with the standard kernel axioms, 3.855 s wall in the [local build](../benchmarks/exponential.txt). The current cutoff uses the unknown smallest positive cubeless win chance on a live board. The next task is a bound independent of that table.

## 12:24 · A numerical cutoff independent of the table

[No gap and counting](moments.md#an-explicit-cutoff). Lean checked that a positive cubeless win probability is at least \(36^{-2\cdot 26^{30}}\) using only the locations of the individual checkers. The two component runs took 3.353 and 3.221 s. The cutoff is effective and extremely loose. Bounding the number of successive distinct probability scales directly on legal positions would improve it.

## 12:31 · Exact exponential rate on every standard match ray

[Large-deviation formula](rate.md). For \(n_i/i\to x,\ m_i/i\to y\) and eventually positive \(m_i\), Lean verifies that \(-\log F(n_i,m_i)/i\to S(x,y)\). The rate is the supremum of the successful one-game price lines including zero. Its zero set is exactly \(x\le\rho y\), and \(S(x,0)=x\log t\). For each \(0<\epsilon\le1\) a score-independent reserve \(K\) gives \(S-\log 2\le-\log F\le K+S+3\epsilon n\). The nonlinear part of the proof uses a quadratic penalty on supporting prices and a single shifted price that cannot be successful. This gives the reverse direction even at a corner of the envelope.

[Component logs](../benchmarks/rate.txt) and [integrated build](../benchmarks/lean.txt). The new Mathlib logarithm dependency took 1,390.540 s to build from existing modules. The subsequent incremental integrated check took 93.150 s wall, 79.155 s CPU and 1,965,520 KiB peak reported by the measurement wrapper. No full-board test has been numerically solved. The next step is to replace the continuum of one-game prices with an explicitly certified finite grid.

## 12:35 · Finite rational algorithm for the rate

[Price mesh](rate-grid.md). The single-game comparison permits rounding a gain base down while lifting a very small loss base. A mesh of \(k(k^2+1)\) rational pairs suffices over the entire quadrant. For a given integer ray the integer scan returns rational brackets of width at most \(4n/k\). Lean verifies both the executable procedure and a precision parameter for width \(2^{-d}\). The proof uses the permutation-reduced finite-board solver as a subroutine. [Component logs](../benchmarks/rate-grid.txt), [integrated rebuild](../benchmarks/lean.txt) 71.982 s elapsed, 41.938 s CPU. Running the certified grid on the standard board would require an impractical fixed-point search. Next, get numerical enclosures without those full-board calls.

## 12:38 · Numerical bounds on the standard rate

[Entropy and geometric comparisons](rate-numbers.md). The exponent of any valid uniform geometric bound lies below the exact rate and the prefactor two always suffices. The conditional entropy bound holds for every \(0<r\le\rho\). An unconditional lower bound comes from the one-away operator. Lean checked these statements. The integrated build used 51.448 s wall and 27.987 s CPU. The [directed numerical run](../benchmarks/decay.txt) tests the logarithm enclosures, checks both collections of 155 plans in total and reports fourteen rays, 1.582 s wall and 14,484 KiB peak. At ratio two the exponent per opposing point is at least 0.00943017 and at most 0.16989904. The endpoint gap is a limitation of these comparisons.

## 12:47 · One-rule contact tables

[One active man](lone.md). Recomputed both ordinary and last-checker tables by 25-variable rational elimination. Legal choices differ only in the order of two dice. A hit is strictly preferable with more than six pips left, playing past is strictly preferable with one through six left, and terminal alternatives tie. The [first sample row](../DoubleSix/LoneCore.lean) using a general maximum and two fully evaluated traces took 14.235 s. Switching to the explicit rule reduced this to 4.334 s. Both packed tables passed kernel replay in 160.392 s total, 126.825 s CPU and 1,970,432 KiB peak. Separate Lean proofs cover [geometry and comparisons](../benchmarks/lone-geometry.txt). A remaining task is to transfer the equations to the general cyclic value theorem and prove both directions of the payoff-range criterion.

## 12:57 · Sharp endgame interval and security

[Sharp price theorem](lone.md#sharp-price-theorem). The move rule attains all post-roll optima on the full one-active-checker contact domain iff the higher-distance award lies between two explicit multiples of the lower-distance award. Necessity uses forced-policy uniqueness. Lean proves exact values, strategy security, checker relabeling, and decimal brackets of width \(10^{-16}\) for both endpoints. All 2,019 Lake tasks passed, with no warnings or placeholder axioms. An independent Python test checked every legal choice at both boundaries. Results concern cubeless symmetric payouts.

## 13:03 · Exact cubeless play on four original men

[Full report](factor.md#exact-policy-and-certified-equity-intervals). Complete four-original-checker checker policy passed independent native replay, including every one of 7,976,078 ambiguous unordered choices on the first enclosure. The maximum interval width for values is \(33/2^{56}\). The [public opening extract](../certs/opening4.json) reports all 15 choices and 210 endpoints. Rebuilt 720,424 point corrections, zero incorrect equations and zero action changes. Independent smaller tables agree throughout. All large grids are reproducible from the versioned generators, hashes and point certificate. Retired the intermediate save and coarse input after verifying digests.

Next run covers up to four **left** of fifteen each with single wins. Plan is 10,579,645,440 bytes for the coarse computation, 14,810,952,032 for wide, 4 threads, about 1–2 hours total from the ordinary run. Reuse space as digests are confirmed. This will supply another subdomain of standard cubeless backgammon.

## 13:06 · Four terminal payouts, two inequalities

[Joint law and exact policy region](lone.md#four-different-payouts). Added a 455-bit-scale unsigned table for the high event and a kernel check of all 122 relevant comparison vectors. The same two witness decisions suffice for arbitrary real rewards distinguished by winner and distance band. Lean proves exact fixed-policy terminal probabilities on the canonical boards and a necessary and sufficient global optimality criterion with security under relabeling. The integrated build passed all 2,027 tasks. Separate replay checked the four probability masses and the remaining two extreme rays in both orientations. The payout test requires no live cube.

## 13:22 · Every lattice rate has an algebraic base

[Algebraicity](algebraic-rate.md). The gain and loss coordinates of all bids above any strictly positive bid in an interior direction are confined to a compact rectangle with a common finite one-game test. Proved attainment and that the exponential of the rate at every nonnegative integer pair is algebraic, including the limiting horizontal direction. The proof checks extension of an infinitesimal perturbation through all real arithmetic and transfer of the finite game equations on the original full board. We avoided a proposed dependency on general separability theory by proving a least-degree argument directly. [Lean](../benchmarks/lean.txt) rebuilt 2,053 tasks without warnings or placeholder axioms. No polynomial for the standard rate was computed. Next goal is finiteness and algebraicity of the actual maximizing pairs.

## 13:24 · Individual optimizing prices

[Finite maximizers](algebraic-rate.md#finitely-many-maximizing-base-pairs). Lean proves there are only finitely many maximizing gain and loss bases for each positive interior rate, including irrational score ratios. Both bases at every lattice maximizer are algebraic. So are all board values of their finite one-game tests. The labels argument uses exact midpoint equations in the full cyclic game. No assumption of smoothness, genericity or uniqueness is required. Integrated verification passed all 2,058 tasks.

## 13:27 · Paired grid storage

Added a [lossless format](storage.md#paired-wide-contact-grids) for the second large snapshot when widths fit in a byte. Recovered and compared every byte at N=2,3,4. The four-original second snapshot fell from 2.71 GB to 112.3 MB. The verified first snapshot and compressed companion remain local. Rechecked hashes before retiring the redundant raw copy. The last-four-of-fifteen computation reached width 64 at step 182. The independent integer check is running.

## 13:29 · Coarse last-four grid

The [single-win computation](../benchmarks/factor-late4.txt) used 1,416.548 seconds elapsed, 5,073.660 CPU seconds, and 10,338,792 KiB peak. Its [independent check](../benchmarks/check-factor-late4.txt) examined 90,564,708,531 legal two-step prefixes. No barrier errors or last-update errors. The maximum width is 64 units of \(2^{-28}\). Verified both hashes and retained the input needed for wide calculation. Started 230 more passes at \(2^{-56}\) with rolling backups.

## 13:36 · Reusing the wide grids for match play

[Post-Crawford replay](late-match.md#packed-checker-replay) for 2-away versus 1-away. Rechecked the original two- and three-checker action certificates after extracting the shared prefix search. All 7,953,353 last-three boards independently matched the earlier take/pass totals. Of 52,674 candidate ordered pairs, 831 require an affine identity. No unresolved responses or declined-offer decisions. The new reader also passed exact rational comparisons on [729 pairs with two slots](../benchmarks/late-match-test2.txt) and [with three](../benchmarks/late-match-test3.txt). Expected peak allocation for the four-left replay is 9.03 GB for the grid, 3.74 GB for the doublet cache and 3.40 GB for compact leader prices, plus overhead. Budget 20 minutes, four CPU threads. Awaiting the wide checker proof.

## 13:43 · A sharp obstruction from a symmetric stochastic game

[Comparison game](toy.md). Built a three-stage alternating game with the ordinary cube that keeps a uniform positive win probability on every rational score ray strictly below the split threshold. A finite strategy with \(O(\log N)\) lottery visits per game suffices, even with the match forfeited on timeout. Thus lowering this universal threshold requires additional game structure. This says nothing new about the precise standard critical ratio. Lean proved the explicit finite guarantee, odds, and the two-state cyclic closure formula. The [integrated verification](../benchmarks/lean.txt) passed 2,070 tasks. For a rational member, [exact generation](../benchmarks/toy12.txt) took 1.160 seconds, 26,624 KiB peak. The independent [rational verifier](../benchmarks/check-toy12.txt) replayed 22,860 values, found 5,114 optimal offers including 2,684 ties, and the corruption test passed.

## 13:53 · Locally neutral quadratic point payments

[Fixed-cap response](heat.md). Generalized the full-game finite label proof to all segment weights. Proved the exact recursion for fresh scores exceeding the maximum award, continuity of the opening price, affine behaviour along every sufficiently short ray from every schedule, and existence, uniqueness and rationality of a common neutral slope on a two-sided interval. The interval size and the standard slope have no practical numerical evaluation yet. Next test is a uniform Gaussian comparison for long fixed-cap matches.

The last-four 56-bit run resumed from the audited coarse result. After checking the new checkpoint header and dimensions at step 280 and rechecking the coarse last-vector SHA-256, retired that roughly 2.2 GiB temporary to reserve space for the fine pair. Reproducible hashes remain in the repository.

## 14:04 · Uniform score comparison and a cap-independent proof method for the edges

[Gaussian comparison](heat.md#from-a-local-inequality-to-a-uniform-normal-approximation). Checked the half-integral and normalization, all-score geometric edge bound including k=0 and Crawford, and a local-to-uniform theorem for the full game. A single one-sided local error of order \(t^{-3/2}\) implies a normal approximation with absolute error tending to zero uniformly in positive scores. Proved this implication by induction with an explicit decreasing reserve. The local error estimate itself is still needed. The 2,083-task integrated build passed.

## 14:13 · Tied cube decisions and exact neutral payments

[One checker per side](lone-heat.md), original and last scoring, cube limits 1 through 64. Generated and independently replayed 14 exact rational coefficients and full policy segments. Reconstructed all 117,796 pre-roll values from 4,900 bar rows and checked 4,241,076 ordered-roll decisions including openings. The last-checker coefficient drops from cap 16 to 32, then rises at 64. A money tie at 6 versus 1 splits in opposite directions on a positive or negative perturbation. The second generation was byte-identical. Native certificate replay and five unit tests passed, including damaged cut data and a comparison with the cubeless high-award chart. No claim of a Lean replay for these files. The standard fifteen-checker coefficient is still not evaluated.

## 14:23 · Finite score bounds from one-game chords

[Cap-dependent entropy test](cap-entropy.md) for any positive scores, including a disabled cube. The proof uses the true fair signed opening and chord bounds for nonnegative exponential prizes. The test reduces to integer products. Verified three examples at 10,900-away against 10,000-away in Lean. The independent Python implementation passed four tests including direct cross multiplication, directed roots and a large-score check. [Measured replay](../benchmarks/cap-bounds.txt) took 4.445 seconds. The 109,000 against 100,000 bounds were separately checked with integer powers.

For the normal approximation, proved a Gaussian polynomial decay bound and a uniform bound for the algebraic expression for the third derivative. The loss from clipping the quadratic coefficient to zero outside the neutral interval is bounded by a constant times the cube of the inverse square root of total points needed. Differentiation and the connection to match-score transitions remain to be checked.

The integrated build passed all 2,091 tasks without warnings.

## 14:40 · Last four cubeless policy certified

[Four-left endgames](factor.md#last-four-of-fifteen). Completed 412 total iterations and an independent replay of 339,136,154 states. Checked 90,564,708,531 mandatory two-step prefixes in each pass. The maximum width in win probability is \(33/2^{57}\). Refined 601,477 exact points to certify all 12,427,895 ordered comparisons with overlapping intervals. No incorrect point, changed action or unresolved comparison in the [final policy replay](../benchmarks/policy-wide-late4.txt). It took 390.154 seconds and 11,625,344 KiB peak. The [fine producer](../benchmarks/factor-wide-late4.txt) used 3,483.184 seconds and 14,472,688 KiB. All earlier last-one exact prices are contained and all common last-three points agree. Rechecked digests and retired the step-400 temporary. The checker proof enables the separate 2-away versus 1-away match replay.

Testing a second form of lossless compression that cuts cycles at bar and reversed forced pass positions. The DFL1 archives require about 526 MB per pair of four-checker grids. Budget 12.5 GB principal storage in RAM and roughly 5–10 minutes on four threads per hash replay. Testing both variants before publication.

## 14:43 · Cut cycles to store the two last-four grids

[Compression and proof of recovery](fold.md). Starting prices on bar and reversed-pass positions suffice for exact reconstruction from the gap bytes. The full 525,646,026-byte archive decoded to both original hashes in 172.659 seconds, 11,465,708 KiB peak. Gaps alone cannot certify prices. Still use the independent checker after decoding. Small tests passed at even and odd iterations and with damaged inputs. Both three-checker variants also matched their scratch grids byte for byte. The four-original archive is being replayed next.

## 14:46 · Both four-checker archives recovered

The [original-checker replay](../benchmarks/check-fold4.txt) also matched both hashes, 176.859 seconds and 11,465,472 KiB peak. Across both variants, 1,053,518,662 compressed bytes in 24 parts reproduce 10,852,357,184 raw bytes. Each replay regenerated 286,462,026 positions including reversed-pass consistency checks. Started the 2-away versus 1-away replay after checking the fine-pair and correction hashes. The Mathlib dependencies are paused for peak memory during the first pass.

## 14:46 · Exact common-policy radius and verified Gaussian lemmas

[One-original-checker calculation](lone-heat.md#kernel-proof-for-the-original-game-without-a-cube). Proved the opening-roll cancellation, price formula and necessary and sufficient range for the fixed policy on every row. Independent [exact fractions](../benchmarks/lone-constant.txt) for high probability, neutral slope and common radius matched the Lean integer products. The maximal radius is approximately 0.111524018917209023, improving on the earlier sufficient 1/16. This kernel result concerns the no-cube game.

The [integrated build](../benchmarks/lean.txt) passed 2,102 tasks. Also checked exponential upper and lower normal bounds, a compactness estimate for the rescaled polynomial, logarithmic shift control and a conditional moderate-deviation squeeze. These analytic implications still require a relative one-game estimate. Directly specializing the compactness theorem to the expanded polynomial hit the Lean heartbeat limit twice. Separating out a bound for arbitrary continuous functions of seven real variables resolved it.

## 14:50 · Formal lossless recovery of contact prices

[Kernel proof](fold.md#kernel-checked-recovery). Checked the feedback cut on full legal paths, a forced-pass equivalence, a doublet cache window bound, the exact last-step reconstruction and its unsigned byte specialization. These results apply to every checker count conditional on the order and width tests. Compiled replay and file validation remain distinct from the proof. Direct Lean checks of the four modules succeeded. Retired the temporary raw original grid after another digest check. Both lossless archives are in the public repository.

## 14:54 · Score-table compression and regression tests

[DCF1](chapters.md#lossless-compression-of-score-tables) stores two Bellman differences per unseeded board. Four raw round trips and corruption tests passed. An early test requested generic exact action proofs for the one-checker five-point chart. That proof search left 252 comparisons open, including ties between distinct opening contexts. The interval verifier passed, and the separate rational [one-checker solution](../scripts/chapters_oracle.py) checks each of the 62,504 contextual entries. The tests use this comparison for that chart and the generic exact checker on the three two-checker cases. No change to the policy checker acceptance test.

Hypergammon plans through three match points have 30 contexts and 19 distinct fields. Estimate 3,262,581,504 bytes of raw table data, a graph with about 890 million four-byte edges, a shrinking graph copy, scratch memory and two pairs of price columns. Budget 10 GB principal RAM and 30–150 minutes for generation, plus independent replay. The post-Crawford four-checker calculation must release memory first.

## 14:56 · Uniform normal limit for the standard opening

[Heat.central](heat.md#the-uniform-limit-for-all-fifteen-checkers). Closed the uniform single-game estimate with differentiation and a cubic Taylor bound. The exact rational response coefficient governs the limit of the full fresh-game win probability for every fixed cube cap, including no cube. Scores are positive points to go before Crawford. This does not yet give the numerical coefficient or handle caps growing with target score. Also proved a [finite exponential bound](cap-entropy.md#a-direct-exponential-form) with explicit parameters. Integrated Lake build passed all 2,289 tasks without warnings, including the four lossless recovery modules.

## 14:58 · All post-Crawford branches through four remaining at 2-away against 1-away

The [four-checker scan](late-match.md#last-four-of-fifteen) closed with 105,980,496 takes, 233,155,658 passes and zero unresolved comparisons. It checked all 12,208,901,544 ordered off-path decisions, including 30,172 exact cancellations among 847,199 distinct overlapping pairs. Conditional signed width ≤37592/(1296·2⁵⁶). Separate exact home dynamic programming found 9,160 decisions where the optimal play necessarily changes between a decisive game and a trailer roll without offering. The largest smaller regret in that search is 1/48. The packed policy agrees with the extremal witness.

## 14:59 · Quantitative limit and moderate deviations in Lean

[Proof and hypotheses](normal-rate.md). Obtained one two-sided estimate with tunable Gaussian tail and argument shift. This gives a uniform bound of order (1+log t)²/√t, and identifies the limit of −t log F / x² as 1/(2σ) for x/√t tending to positive infinity and x/t tending to zero. Kernel proof for the standard opening at any fixed maximum cube, no computed constant or uniformity as the cap grows. All 2,295 integrated Lake tasks passed without warnings. The last-four raw files passed another digest check and can be recovered from the published archive.

## 15:09 · End-to-end proof of a strict decision change

[Kernel theorem](late-match.md#proof-for-the-specific-move-change). Full fifteen-checker interpretation for the 3,3,3,3 against 1,1,1,4 example on double ones. Proved both legal traces, all roll menus and the stated win probabilities on the accepted and omitted double branches. Every legal move loses at least 29/972 in the decisive game or at least 1/48 on the other branch. The proof uses 144 live pairs in a closed subgraph and probabilities on a 1/11,664 grid. The [reproduction](../benchmarks/check-switch.txt) regenerated the exact same Lean input and checked the independent Python result. The integrated build passed 2,304 tasks including [score-grid recovery](../DoubleSix/FoldScore.lean).

The next replay target has 83 live one-sided shapes, 6,889 positive ordered pairs and two fields at each pair. Test the time and memory consumption of small verification blocks before selecting a size. The closed example required 28.7 seconds for a single combined replay and 3,957,020 KiB peak. Allow minutes and a few GB using sequential blocks.

## 15:22 · Complete three-left home replay inside the standard match

[All 6,889 ordered pairs](late-match.md#kernel-verification-for-all-three-left-home-positions), including all legal moves on all 36 ordered rolls. Checked both decisive and leader-at-center prices and proved the trailer's policy equivalence even on the branch after declining a double. The initial [six-block replay](../benchmarks/home3-lean.txt) took 699.478 seconds and 4,496,148 KiB peak. The subsequent generalization deduces off-tray occupancy and carries the optimality equivalence. Regeneration, cross-comparison to win6 and the integrated 2,314-task build passed. The numerical scan found 107 decisions with disjoint optimal endpoints at this size.

All 19 candidate Hypergammon score columns are written. The first independent verification shows unresolved overlaps around zero in the one-away post-Crawford field. Testing a separate, potentially narrower fixed-profile enclosure for those orientations. Until the whole scan closes, no exact policy claim follows.

## 15:31 · Hypergammon through three points

[Exact optimal decisions at 30 score and cube contexts](chapters.md#hypergammon-through-three-match-points). The 36,735 failures in the first scan all came from two centered orientations. Another policy-specific barrier pass tightened 2,021 rows, with choices unchanged. All 5,440,093,452 distinct ordered decisions passed. The signed width is at most 128 units at 56 fractional bits. The compressed archive matched all 19 raw digests. A separate 1,821-branch argument proved exact equality of the three-away post-Crawford and two-away Crawford opening chances in this variant.

Testing capped money charts on the same Hypergammon graph. 13 fields for the original population at cap 64 and 12 for the last three of fifteen. Each needs at most 2.24 GB raw disk, about 8 GB RAM for the producer and one further replay. Allow 30–60 minutes per chart on four threads. The original game has different terminal awards and different centered cube options under Jacoby.

## 15:33 · Packed formal replay through four active home checkers

[Full mathematical description](parallel-home.md). Proved exact maximum, range and carry tests for packed natural numbers. Checked single-step menus and insertion witnesses for all shapes. All 43,681 ordered home pairs, and 1,572,516 ordered decisions per phase, transfer into the Lean match model. Every stored decisive value matched win6. The first compile of the ten individual blocks took about 322 seconds including a failed final join. The elaborator inferred the wrong length from a sum expression. Writing the total as a numeral fixed the join without changing the blocks or the data. [Successful final build](../benchmarks/parallel4-lean.txt) and 2,335-task integrated run. Size five has 461 live sides and 212,521 pairs, about 5 MB of source. Budget 4–6 GB RAM and up to two hours of kernel replay.

## 15:39 · Global enclosures by strict comparison

[Mathematical argument, format and tests](corridor.md). Proved the maximum-violation argument and the interior pass breakpoint in Lean. Composed the checker and cube tests with the full fifteen-checker normalized operator. Replayed all four small archives, including negative tests. The two-original search hit a magnitude limit with one preliminary sweep but succeeded with two. Concrete enclosures use independent native replay. Integrated Lean build passed at 2,338 tasks.

The four-checker memory census found 1,620,229 of 9,737,910 eight-lane bar blocks empty. Two 56-bit grids and compact scratch are projected at 15.45 GB plus indices and runtime. Test the representation at smaller sizes before attempting production.

## 15:49 · Alternating enclosures for owned rights

[Method, storage and evidence](rights.md). Lean proves preservation of minimum off counts, the ±1 bound when both players have borne off and validity of alternating directed steps, including reuse of the newly rounded take price. Integrated build passed at 2,341 tasks. The compressed eight-lane bar directory fits two high-precision grids in 15.56 GB of principal allocations. The small tests passed, as did the previous cubeless regression suite. The new scan independently checked both owners at Hypergammon steps 7 and 10, 1,391,541,950 two-step prefixes per scan. These tests do not establish a four-checker solution. Before a production run allow 4–6 hours CPU wall time for two phases, 16 GiB physical memory, up to 16.3 GB of checkpoint space and separate verification time. Avoid overlapping the high-precision job with other large computations.

## 15:58 · Capped Hypergammon

[Exact checker and cube decisions](chapters.md#capped-hypergammon-money-play) on all 7,953,353 live boards at 26 contexts across ordinary and Jacoby scoring. The independent policy replay passed 3,722,169,204 distinct ordered decisions with zero unsettled comparisons. All 15 opening throws have unique best endpoints shared by the two conventions. The sign of the scoring change reverses at 2–1. The compressed stream passed re-expansion. Started the corresponding last-three-of-fifteen computation. The raw original-population working files can now be released after publication.

## 16:05 · Relative match probabilities

[Proof and precise scope](relative.md). Lean establishes a global comparison by shifting the normal argument in score units by a constant times 1 + log t + x²/t where t is total points remaining and x is the gap. It implies a uniform O((1 + log t)/√t) bound and multiplicative accuracy tending to one for every gap o(t²ᐟ³). This covers optimal pre-Crawford openings in the full fifteen-checker game at every fixed cap. Constants for the 15-checker game remain unevaluated. Integrated Lean build passed at 2,356 tasks. Next investigate the relation to curvature of the rational-ray exponents.

## 16:19 · One perturbed roll for convergence, residuals and stake growth

[Theorem and measurements](drift.md). Lean verifies a weighted contraction throughout a narrow invariant box, residual error multiplied by the coordinate weight, geometric convergence, and uniqueness among global normalized solutions after a valid finite alternating trajectory. It also verifies the per-turn stake and loss tests for all retained moves. Integrated build passed at 2,362 tasks. The independent native replay passed at all 7,953,353 boards both for Hypergammon and for last three of fifteen, with respective peaks 79 and 69. The two additional weight archives total 13,498,162 bytes. The native price verifier checks the final step and both stationary inequalities. Reproducing the earlier finite trajectory uses the producer.

The [sparse exact proof](rights.md#exact-comparisons-inside-a-narrow-table) also passed both small populations. In the two-original case it resolved 52,962 checker overlaps with 5,667 inductive points, and in the last-two case it needed an affine identity. Regenerate the flags on replay. The independent numerical checks are not kernel proofs of the native software. The next cost drivers are working memory and many passes over the 339,136,154 four-checker boards.

## 16:19 · Five-checker home proof

[Kernel-verified home positions](parallel-home.md#five-checker-example) now cover 212,521 live pairs, 7,650,756 ordered decisions per phase in the decisive and centered post-Crawford two-away against one settings. The 22 blocks and final theorem passed using 2,318 CPU seconds. Regeneration and all win6 comparisons matched. Integrated build passed at 2,386 tasks. Started the six-checker extension with 923 live sides, 77 blocks, two rows per theorem, a pilot estimate of 2.5–3.5 hours at one core and up to 6 GB RAM. It uses a proved direct high-index packing recurrence.

## 16:36 · Owned and centered Hypergammon replay

[Centered calculations](center-rights.md) cover all seven distinct rights over the two scoring populations. The 7,953,353-board audits found no residual action comparisons. A 63,626,824-endpoint test verified that the fine owned boxes are contained in the coarse ones. The sparse native replay and a rank-based Python reader handle Jacoby and ordinary center, including the opening. The reader supplies the normalized policy, while the earlier safe player implements a switch after deviations.

Launched the four-original owned sweeps with a planned 8.86 GB working set, up to 8.14 GB of checkpoint space and an initial budget of 210 steps. Retired the hash-checked local 15-home scratch grids to make room. The commitments and reconstruction commands remain versioned. Current throughput suggests around 75 to 100 minutes with a simultaneous Lean calculation. This is a price search, with the independent barrier, weight and comparison checks still to do.

## 16:37 · Where a 64 cube changes a strict decision

[Last three with a cap](chapters.md#last-three-of-fifteen-through-cube-64). All 12 fields passed native replay including sparse exact ties. The two sets of scoring contexts share the same data. Every one of 31 centered double/take to double/pass changes was rechecked as a strictly optimal double in both games. Passing at the cap of 64 versus taking in the unlimited game is the only direction of strict reversal on the last offer. An initial inference that ten ties persisted across *both* games at *all* stakes failed at the last stake. Five of the ten unlimited ties are strict capped passes there. The comparison now checks every ambiguous interval. Next prove the alternating direction independently of the numerical results.

## 16:45 · Two different limits involving the cube

[Match decay](cap-rate.md). For fixed positive cube exponents the full standard game has a one-game variational formula on every nonnegative score ray. Lean proves that all rates agree with the ordinary tournament rate outside a strip of height C times the first score divided by the cap. In particular every positive ordinary rate is eventually exact. The initial finite-score error still depends on the cap.

[Money play](cap-parity.md). Once owned, the two parities of increasing caps converge monotonically from opposite sides to the two extremal values. Every first-take price converges if and only if the entire normalized system is unique. Centered values have nested personal bounds. Lean checked both comparisons for all standard boards and either Jacoby flag. This explains the earlier observed reply directions. It does not show that either convergence or nonuniqueness actually holds everywhere.

Next aim is to attain the separate lower and upper guarantees safely, even without a uniqueness assumption. Try a small charge per live turn in the iteration from a strict outer bound. The difference in price at the exact and charged decision trees may pay for switching to a finite strategy after the first costly deviation.

## 17:01 · Attainment for every standard pre-roll money position

[Proof, hypotheses and status](attainment.md). Lean now models full-history actors, every legal ordered roll and checker trace, the complete pre-roll cube tree, expected absolute stakes and ordinary signed expectation in the integrable case. The controller uses an initial optimal mode and a counter after costly deviations. The least normalized price in the player's signs is the greatest attainable safe guarantee, even against all opponents. Restricting the inner opponent to strategies that are also safe makes no difference. No uniqueness assumption is needed. This replaces the earlier sufficient guard conditions for theoretical existence of security policies. The small numerical guards remain useful computational certificates.

A positive fee in a finite clipped iteration provides a strict stake budget while preserving the strict comparisons between optimal and suboptimal branches. This avoided an initially considered compactness argument for a positive eigenvector. At a particular root, equality of the two prices is equivalent to a saddle with defined payoffs against every unilateral strategy. The new theorem does not show equality in general or supply a practical global table. Full integration passed [the rebuild](../benchmarks/lean.txt). Next include roots inside a turn and the opening lottery, then develop smaller executable witnesses.

## 17:06 · Opening and partial turns

Extended attainment, safe-opponent equivalence and the saddle criterion to any phase, with the initial partial turn kept separate in terminal sums. The fresh lottery has 30 unequal ordered rolls. The counter treats a take and the compulsory roll as one turn. [All-phase theorem](../DoubleSix/CashPhases.lean) and [truncation](../DoubleSix/CashEntryClip.lean) passed the full build. Next derive a terminating rational witness search and check executable choices and memory updates.

## 17:11 · Total rational strategy and decision procedure

[Algorithm, costs and interfaces](cash-code.md). Proved the fee can be a reciprocal of a positive integer, justified natural-number search over fee and horizon and matched the two executable bit controllers to the real security policies. The rational compiler preserves each tree with its full action order. The checker decoder returns a path satisfying the declarative turn rules. Checker, roll/offer and response choices attain the exact root prices with fresh memory. A separate theorem decides existence of a saddle at any phase. The executable search remains far beyond the machine for a full board, even before considering recursive recomputation. Next test a compressed search on a small nonunique cyclic game.

## 17:21 · Single-pass guard and geometric truncation proof

[Method, constants and test case](sweep.md). Halving the charge after each sweep reaches a successful guard in finite time. The reachable memory gives a uniform geometric bound on signed cutoff error after any legal starting tree. This is a mathematical convergence result with an impractically large worst-case constant.

The first tabulation as a function failed the runtime smoke test, with no output after more than a minute even on a four-state game. Stopped those exploratory runs and switched to explicit lists of rows. The [test module](../benchmarks/quarter-lean.txt) then checked in 4.58 seconds. Both controllers and the separate Python fractions run stop at 19 with identical entries. Security and absence of a saddle in this toy game were proved separately in the kernel. The full build passed. Next try solving the affine policy induced by each guard iterate and certifying the result, avoiding enumeration of global candidate vectors.

## 17:28 · Rational recovery without price enumeration

[Policy elimination](pivot.md) passed standalone and integrated proofs. A greedy frozen turn program preserves both the extremal price and the strict lower inequality in sufficiently late charged sweeps. Scalar elimination preserves that inequality and certifies every pivot, in any order. Updating D+1 columns suffices for the linear solve. A separate acceptance test can stop earlier. The cyclic four-state execution recovered both price vectors at sweep 19. Dense storage is still quadratic and there is no practical sweep bound for the full game. Next remove checker permutations while preserving exact branch order.

## 17:33 · Lossless canonical money program

Proved equality of the ordered action trees after mapping every successor to its sorted key. [Canonical indexing](pivot.md#canonical-keys-with-the-same-ordered-choices) removes permutations of identical checkers. The correspondence retains both control functions, the stopping bound and the least price in either player's signs. The full build passed. The remaining static placements alone still exceed 64-bit capacity.

## 17:45 · A reachable game with no common price

The [four-point example](reduced-cash.md) is now verified end to end in Lean, from a six-turn route to the two greatest guarantees and failure of the saddle condition, with a four-board closed continuation. At every finite cap the equilibrium exists. Its price alternates between 1/7 and 2/7 per unit with the parity of the number of further takes. This disproves convergence as a consequence of short checker duration alone. The corresponding standard-board question remains open.

Estimated under 100 MiB for each reduced sparse run and under a minute apiece. Rejected several policy proposals before all separation conditions held. Checked all 19,248 signed fields independently and reproduced both files byte for byte. Found 77 positive gaps on four points (12 reachable), zero on eight. Tested corrupted certificates and policy queries. Corrected a query display error using a checker coordinate instead of the common denominator. Lean replay for all reduced money rows is still distinct work from the kernel proof of this counterexample.

## 17:51 · Large payouts and quantitative cap limits

[Uniform tail estimates](large-stakes.md) for the full standard program, in Lean. If N is the successful guard index, \(d=2^{-N}\), \(q=2+d/7\), the absolute final multiplier times \(q^{\#\text{takes}}\) has mean at most \(42q^{N+1}/d\). The current stake can be restored by scaling. The proof charges the price difference until a strict opposing deviation, then the reserve. No uniform duration estimate enters this constant.

Linearity along the guard segment bounds personal-cap approximation and each parity subsequence of a common owned cap, even when the unlimited equations have multiple solutions. The error at n remaining takes is at most \(7(1-d/7)^{\max(n-N,0)}\). Need numerical guard indices for effective standard estimates and a sharper description of the common centered cap. Integrated build passed.

## 17:51 · Four original checkers, coarse box and stake test

Budgeted 210 directed sweeps at 2²⁷ on two rights, 8.86 GB in the generator plus 5.43 GB retained. Preflight the widths by independent streaming inspection. At most 256 weight iterations planned, starting at zero, using 11.58 GB plus runtime and a 1.36 GB result. Expect one to two hours on four virtual CPUs shared with one Lean worker. Independent move replay with the full interval cache needs about 15.6 GB, so defer it until the six-checker Lean run has released its memory. The stake replay uses a smaller separate prefix cache.

## 18:01 · Three rights from the ordinary center

[Recovery and parity](center-recovery.md). Proved an order-preserving bijection and sup isometry on real ordinary fixed points. Two bounded optimal stopping problems recover the owned prices, and a third gives Jacoby. Proved convergence with a geometric error to each of the two selected centered games. Convergence at every ordinary centered pre-roll state is equivalent to saddle existence in every phase, for either convention. Global equality remains open.

Estimated below 100 MiB and a few million to tens of millions of integer row visits for the larger compressed example. Implemented and kernel-checked the mathematical integer update rule, then independently reconstructed the DSRC1 files, with no supplied owned or Jacoby prices. Four points used 6,846 bytes and eight points 549,598, including denominator and sweep index. All 19,248 signed fields reproduced byte for byte and passed the separate audit and corruption tests. The eight-point decoder used 16.5 MiB and 44.4 seconds wall time. The reduction eliminates two thirds of the ordinary fixed-point unknowns. The bounded oracle costs still have to be paid.

## 18:18 · An exact cube decision without whole-game equities

[All six symmetric five-point closures](dance.md). Proved in Lean that either named player can choose to roll with an owned cube without loss of security at every equal physical bar position with five home points made. Once both have borne off a checker the take is strictly better than the pass by at least 39/61 for the responder. No uniqueness assumption, for both scoring conventions. The six extremal prices have closed forms in the six entry-roll means. Proved interval propagation, exact criterion for a saddle at either owned right, cost of redoubling, and lower bounds on the separation that follow from a single barrier.

Budgeted six lists of at most 23,751 four-piece multisets and constant storage. Static census 52,956, strict-take subset 9,624. Independent generating-function counts agreed at every off count and entry die. The necessary reachability test leaves 8,520 and 1,224 respectively. The initial synthetic unit test assumed the centered lower price equaled the owned lower price when all six inputs were 1. The equations give 121/1098 and 11/61, respectively. Corrected that expectation and checked the branch equations directly. No full-size exit estimates used as evidence. Next seek the corresponding elimination on asymmetric boards and an effective certificate for an actual 15-checker gap.

## 18:42 · Eliminating forced passes and saving one side

[Pass blocks](pass-block.md). The full standard upper security solution can be computed by decreasing sweeps on just one player's bar rows, with exact acyclic extension after each step. Both guarantees recover by name exchange. Proved the local greatest-root formula at any slope, convergence without assuming continuity of the root selector, the rank \(25P_0+P_1\), restart and a reduced postfixed certificate theorem in Lean. A positive difference of blocked dice is playable for an unbarred opponent. Hence the local slope is at most 4/9 unless both players are on the bar. Two independent counts find 265,961,866,014 static unlocked boards with local slope at least one, of which 115,114,360,950 pass the home-entry test. Those are possibilities for difficult local behavior. No global gap follows.

Budgeted a few minutes, under 100 MiB for two active checkers, CPU only. On both 106,552-board tests, eliminating empty rolls alone saved zero sweeps. Using the pip order as well cut 242 to 60 for original populations and 249 to 61 for last-of-fifteen. Five-step restarts exactly regenerated both tables. The independent checker verified all cube and checker decisions. Subsequent one-sweep decoding from 8,476 retained rows achieves respective widths 68 and 70 at scale \(2^{56}\). All four one- and two-checker charts together take 425,488 compressed bytes excluding the manifest. Replay regenerates and checks the safety guards without using the older charts. Malformed checkpoints, altered prices, invalid point offsets and a zeroed weight certificate were rejected. Full static reduction still leaves 8,591,076,548,947,655,358 candidate rows. Need stronger structural elimination or bounds that work from partial sets.

## 18:53 · Fewer candidates for local nonuniqueness

[Only three ordered blocked-face pairs](local-gap.md) can give multiple local roots at the exit prices of a real solution. Both players need positive contribution even without owning the cube, so no completely blocked side can qualify. Lean proves there are then at most three local pairs, gives necessary and sufficient inequalities and turns their separation into a lower bound on the gap in the full game. The ordinary centered price inherits the bound. A two-corner test accepts interval data. The static upper count is now 252,595,617,156 before the entry condition and 112,175,112,060 after it.

Estimated under 20 MiB for the synthetic grid. An independent 3-by-3 active-equation replay checked the rational reader and interval comparisons, including an asymmetric example with spreads 1/4 and 3/10. No proof those prices can occur in the game. A full optional GNU ranking of the 52,956 equal five-point positions is running to identify candidates, with batch checkpoints. Budget from 512 cases is 430 CPU seconds and up to three hours wall time including sleeps inside the benchmark engine, under 200 MiB and 10 MB on disk.

## 18:59 · Last six at home in the kernel

All 851,929 ordered pairs, including every decisive win probability, the two-away to one-away post-Crawford game and all checker prices after omitting the offer. 30,669,444 ordered roll decisions per phase. [Proof details and example](parallel-home.md#six-checker-proof-and-example). The first run checked all 77 blocks of decisive equations and move enumeration, then I terminated its final indexing check when combined anonymous memory exceeded 16.4 GB alongside the four-checker weight calculation. No earlier blocks were lost. A new compositional coverage proof divided the index check into 22 blocks. The final theorem passed and the full project built cleanly. All decisive probabilities agreed with the independent exact archive. Combined CPU for the two Lean invocations was about 7,332 s. The size-seven uncompressed input at this packing density is near the GitHub per-file limit and calls for splitting and faster kernel replay.

## 19:04 · A cap uniform over match lengths

[Proved in Lean](growing-caps.md) that on every score ray the ordinary tournament decay rate holds for any sequence of caps increasing to infinity, however slowly. Before passing to the limit there is a single finite logarithmic error bound for all caps of at least two. The loss depends only on the first score and a freely chosen integer resolution. The ordinary match obeys the same estimate. Integer replay and three tests passed in well below 10 MiB of data.

A physical rank plus complementation below half replaces the previous bound based on labeled checkers. The resulting exponential test at gain e works at height 66. This remains an enormous universal cutoff. The resulting finite errors are only informative at extremely long scores. Full Lean build passed without warnings. The standard opening value and the exact critical ratio are still unknown.

## 19:14 · Paying for an extra redouble

The previous finite-score constant came from the rarest possible positive cubeless winning chance. [Replaced that dependence](growing-caps.md#paying-for-the-last-offer) with a small change to the loss price. At an extra offer the old roll is at most the average of the new pass and an old take under the adjusted award. Lean checks the Bellman inequality, the score induction and the full-opening rate difference of at most \((\log 2)2^{1-k}x\) for every \(k\ge2\). Exact equality at positive rates retains its earlier sufficient cutoff.

At the same q the new quadratic penalty is \(2^{63}\) times smaller. The optimized bound at \(n=10^{32}\) falls from 0.004721606 per point to less than \(3.74\cdot10^{-9}\). Three updated integer tests pass. Practical precision at normal match lengths remains open. Next use the offer comparison to shorten the finite rational price calculation.

## 19:16 · Four original checkers, both owned cube rights

The [independent price and weight replays](drift.md#four-original-checkers) passed for every one of the 339,136,154 boards. All normalized solutions agree on these rights, with widths at most \(62/2^{27}\) and a certified weighted contraction factor at most \(100/101\) in the box. The finite lower and upper strategies are within \(4.62\cdot10^{-7}\) per normalized stake. All 90,564,708,531 two-step prefixes were checked in the drift pass. Native regeneration of earlier directed steps remains part of the trust boundary.

Results include 115 unsettled offer choices, 40 unsettled replies and 28,450,390 ordered checker overlaps. After measuring the first runs, budgeted a further 224 sweeps at scale \(2^{56}\), about 2–3 hours on four cores. Projected 15.56 GB for principal arrays and 10.86 GB additional disk including the two final files. Reuse a penultimate checkpoint to avoid a third file at full size. A subsequent replay must check containment in the coarse box, both stationary inequalities and every unresolved decision. Centered rights require their own computation.

## 19:20 · Hit images and sparse memory

[Lean proves both directions](hit-cache.md) of a position-independent characterization of the mover immediately after a hitting step. For four checkers the condition removes 708,147 additional eight-lane blocks from the high-precision scratch array, saving 861,106,752 bytes. The address scan took 46 MiB or less and checked 641,812,092 hit destinations against an independent count. All 12 price digests in a comparison through three checkers match.

A proof importing much of Mathlib made little progress with roughly 1.2 GB available to memory-mapped files during the four-checker sweep. Interrupted this auxiliary compile for later retry. The small hit proof uses only Std and completed. Next test packing individual live lanes and resume high precision from a sweep boundary.
