# Project Double Six

**Standard backgammon remains unsolved here.** This directory contains a [Lean-verified exact algorithm](DoubleSix/Exact.lean) for bounded play, exact solutions of restricted games, and independently checked numerical bounds for larger slices. [Exactly optimal cubeless checker play](docs/exact-play.md) is certified on every Hypergammon board and on every standard board with at most four checkers left per side. The results use faultless, untimed play. Original code, text and generated data here are [MIT licensed](LICENSE). Third-party rules retain their own rights.

[Working paper (PDF)](paper/main.pdf) · [LaTeX](paper/main.tex) · [Storage and data](docs/storage.md) · [Rules](docs/rules.md) · [Theory](docs/theory.md) · [Unlimited money](docs/unlimited.md) · [Extremal certificates](docs/extremal.md) · [Guarded attainment](docs/attainment.md) · [Safe exact money decisions](docs/safe-money.md) · [Prior work and GNU benchmark](docs/literature.md) · [Research ledger](docs/ledger.md) · [Lean entry point](DoubleSix.lean) · [Measured runs](benchmarks/)

## What has been checked

| Domain | Result | Evidence |
|---|---|---|
| [Indexing all placements](docs/complexity.md) | 65 bits for arbitrary live unlocked boards, 64 suffice from the opening | [Lean capacity](DoubleSix/Capacity.lean), [64-bit proof](DoubleSix/Word64.lean), [cross-checks](benchmarks/ranking.txt) |
| Full 24-point, 15-checker move model | Legal trace enumeration, checker conservation, uniform [1,260-turn survival bound](DoubleSix/Faster.lean), unique bounded-game Bellman fixed point, [security against mixed deviations](DoubleSix/History.lean), [computable depth for capped money](DoubleSix/Depth.lean) and match recursion | [Lean](DoubleSix/Full.lean), [tail](DoubleSix/Tail.lean), [policies](DoubleSix/Saddle.lean), [match](DoubleSix/Match.lean). Theoretical bounds, no feasible full enumeration |
| [Four- and eight-point contact games](docs/reduced.md), two checkers each, two-sided dice | Exact strong solutions for all 262 and 2,144 live boards, with both ordinary and singles-only scoring | [Lean rules, table replay, stopping, optimal play and opening](DoubleSix/ReducedResult.lean) |
| [Four- and eight-point money games](docs/reduced-cash.md) | 77 security gaps on four points, 12 reachable. Exact saddle on every eight-point board. Reachable owned price alternates between 1/7 and 2/7 at finite caps | [Kernel proof for the alternating example](DoubleSix/CornerLimit.lean), [all-board integer replay](benchmarks/reduced-cash-replay.txt) |
| [All separated 24-point races](docs/separated.md) | Exact finite-depth algorithm for rational awards, plus [unlimited money values and strategies](DoubleSix/OpenRace.lean). At most 65 turns in six-point homes | [Lean proof](DoubleSix/RaceEval.lean), [endpoint reduction](DoubleSix/Padded.lean) |
| One and two left in each home | 36 and 729 exact live win values | [Kernel replay](DoubleSix/Replay.lean), [security](DoubleSix/Security.lean), exact text policies |
| [Three left in each home](docs/late-match.md#kernel-verification-for-all-three-left-home-positions) | All 6,889 live pairs with up to three left in each home at two away against one after Crawford. Exact decisive and centered values and all legal move prices | [Kernel replay](DoubleSix/Home3Final.lean), [policy equivalence](DoubleSix/HomeMoves.lean), [cross-check](benchmarks/home3.txt) |
| [Packed home-board proofs](docs/parallel-home.md) | Through six left, 851,929 live pairs at two away against one after Crawford. Decisive play, replies and every legal checker price | [Lean](DoubleSix/Parallel6Final.lean), [reader](scripts/parallel_home.py) |
| One-sided home | 54,264 exact minimum-mean times counting the empty board | [C++ and separate Python replay](docs/certificates.md) |
| Up to six left each in home | 851,929 pairs with exact win probabilities and three unlimited-cube equities | [Win certificate](certs/win6.txt.xz), [cube fields](certs/home6.xz) |
| [Eight original checkers in each home](docs/vault.md) | Exact ordinary and Jacoby money cube values at all four rights on 9,012,004 live pairs | [Independent arithmetic replay](benchmarks/vault8-stress.txt) |
| [Up to ten left in each home](docs/precise.md) | Exact cubeless equity for 64,112,049 live pairs by streamed replay | [Arithmetic and policy margin audit](benchmarks/check-precise10.txt) |
| [Full six-point homes, up to 15 each](docs/precise.md) | Exact cubeless equity and optimal play at all 2,944,473,169 live pairs, including gammons. A 48-bit fractional grid suffices for optimal play | [Independent exact replay](benchmarks/check-precise15.txt), [closest projected gap](benchmarks/price-gap15.txt), [conditional Lean theorem](DoubleSix/Grid48.lean) |
| [Full six-point homes, owned cube](docs/vault.md#all-standard-six-point-homes) | 5,888,946,338 exact prices. 947,954,507 strict redoubles and 25 indifferent replies | [Independent replay](benchmarks/audit15-owned.txt), [stage commitments](certs/vault15.owned.rows) |
| [Full six-point homes, centered cube](docs/vault.md#all-standard-six-point-homes) | 5,888,946,338 exact ordinary and Jacoby prices. They differ on 69,929,968 pairs | [Independent replay](benchmarks/audit15-center.txt), [stage commitments](certs/vault15.center.rows), [exact query](src/vault_query.py) |
| Full six-point homes, owned and centered cube | 11,777,892,676 bounded fields including redoubles and Jacoby, width ≤40/16,383 per unit | [Certificate](docs/homecube.md), [owned audit](benchmarks/check-c15.txt), [center audit](benchmarks/check-center15.txt), [Jacoby](benchmarks/check-jacoby15.txt) |
| Up to five **left** per player in standard non-contact play | 130,890,631 pairs, four exact values each including unrestricted money cube | [Race equations and data](docs/cube.md), [independent exact sweeps](docs/race-sweep.md) |
| [One active checker each, including contact](docs/lone.md) | Exact cyclic solution in Lean on 601 boards for the last of fifteen and the one-original variant. Same policy under a sharp [four-payout criterion](docs/lone.md#four-different-payouts) | [Value and strategy proofs](DoubleSix/LoneSolution.lean), [independent replay](benchmarks/lone-extremes.txt) |
| One **original** checker each, including contact | 601 exact cubeless values, [exact unlimited money values and safe policies](docs/unlimited.md), capped money with and without Jacoby, all scores through a five-point match | [Renewal method](docs/contact.md) and [cube certificates](docs/cube.md) |
| [One active checker, quadratic payouts](docs/lone-heat.md) | Exact rational opening responses and optimal policy segments at all seven cube caps through 64, both scoring systems | [4,900-row certificates](certs/heat), [independent replay](benchmarks/check-lone-heat.txt) |
| [Standard post-Crawford play at every score](docs/series.md#standard-fifteen-checker-theorems) | Exponential bounds with an algebraic rate of degree ≤6, [limiting periods 1, 2, 3, 4 or 6](docs/periods.md). Optimal trailer double after the leader bears off any checker | [Opening law](DoubleSix/PostScores.lean), [polynomial](DoubleSix/Sextic.lean), [limit theorem](DoubleSix/PostLimit.lean), [threshold and price](DoubleSix/Leader.lean). No numerical opening solution |
| [Standard opening scores through 25-away](docs/envelope.md) | All 625 positive pairs in Lean, 63,001 through 251-away by integer replay. Score monotonicity and half the fair one-point series as a universal lower bound | [Kernel replay](DoubleSix/ScoreTable.lean), [all scores](DoubleSix/EqualSteps.lean), [larger table](certs/envelope251.txt.xz) |
| [Standard matches with a proportional deficit](docs/frontier.md) | A rational critical ratio lies in [1, 1.09773). Exponential decay above it, a positive uniform lower bound below it. Value unknown | [Lean phase theorem](DoubleSix/TiltPhase.lean), [finite test](DoubleSix/TiltTests.lean), [rationality](DoubleSix/TiltRational.lean), [verified algorithm](docs/elimination.md) |
| [A symmetric comparison game](docs/toy.md) | Shows why the bound 1.09773 is sharp across a larger class of games. Exact auxiliary values through 12-away | [Lean](DoubleSix/ToySharp.lean), [rational table](certs/toy12.xz) |
| [Exponential single-game tests](docs/moments.md) | A successful finite test gives a uniform geometric ceiling with prefactor two. Beyond a finite threshold extra minimizing offers do not change the auxiliary value | [Large stakes](DoubleSix/ExpExtend.lean), [price tests](DoubleSix/ExpBound.lean) |
| [Long standard matches](docs/rate.md) | Exact formula for the exponential decay rate along every limiting pair of scores. The rate equals the supremum of the one-game bounds | [Lean limit theorem](DoubleSix/RateLimit.lean), [uniform finite error](DoubleSix/RateLower.lean), [zero set](DoubleSix/RateShape.lean) |
| [Fixed-cap match decay](docs/cap-rate.md) | Every strictly positive ordinary tournament decay rate agrees exactly with all sufficiently large fixed caps | [Proof for all score rays](DoubleSix/CapStabilize.lean) |
| [Arbitrarily slowly growing cube ceilings](docs/growing-caps.md) | Same decay rate as ordinary play. Explicit finite-score log error uniform over all positive cap exponents | [Limit](DoubleSix/UniformLimit.lean), [finite bounds](DoubleSix/SoftFinite.lean), [integer calculator](src/uniform_score.py) |
| [Algebraic rate bases](docs/algebraic-rate.md) | The exponential of the rate in any integer direction is algebraic. Positive interior rates admit finitely many maximizing pairs, both bases algebraic at integer scores | [Lean](DoubleSix/InfWinners.lean) |
| [Rational algorithm for the rate](docs/rate-grid.md) | A single finite grid for all score ratios, with a prescribed absolute error at a requested integer pair. Theoretical runtime | [Lean procedure](DoubleSix/RateSolve.lean), [verified price tests](DoubleSix/RateOracle.lean) |
| [Numerical rate bounds](docs/rate-numbers.md) | At twice the opposing distance the standard rate is in [0.00943017, 0.16989904]. Fourteen evaluated rays | [Lean comparisons](DoubleSix/RateEntropy.lean), [directed integer evaluation](benchmarks/decay.txt) |
| [Critical scores and their neighborhood](docs/critical-band.md) | At \(n=\rho m\) a binomial mass divided by 14 is a lower bound. The uniform geometric estimate holds exactly above the critical ratio | [Lean comparison](DoubleSix/TiltCompare.lean), [critical score](DoubleSix/TiltAtom.lean), [converse](DoubleSix/TiltNecessary.lean), [examples](benchmarks/critical.txt) |
| [Both opening scores growing](docs/split.md) | Exponential decay above 1.0977296… in standard matches. Sharp for the paired comparison method | [Match proof](DoubleSix/StakeMatch.lean), [equivalence](DoubleSix/StakeSharp.lean), [155 witnesses](benchmarks/split-replay.txt), [query](src/rate_query.py) |
| [Finite scores with a cube cap](docs/cap-entropy.md) | Integer entropy test. With cap 2, the side 10,900 away against 10,000 away wins at most 4.123% | [Kernel examples](DoubleSix/HeatFigures.lean), [numeric replay](benchmarks/cap-bounds.txt) |
| [Fixed cube caps at interior scores](docs/heat.md) | A unique rational response to small quadratic shifts in point awards, even at tied actions | [Local affine proof](DoubleSix/HeatStar.lean), [neutral interval](DoubleSix/HeatScale.lean), [rationality](DoubleSix/HeatRational.lean) |
| [Fixed cap, full standard opening](docs/heat.md#the-uniform-limit-for-all-fifteen-checkers) | Uniform normal approximation over all positive scores as their sum grows. The variance parameter is rational | [Lean theorem](DoubleSix/HeatLocal.lean) |
| [Rate and moderate deviations](docs/normal-rate.md) | Uniform error at most a cap-dependent constant times (1 + log t)²/√t. Exact leading exponent for every deficit between √t and t in the asymptotic sense | [Combined theorem](DoubleSix/HeatModerate.lean) |
| [Relative comeback probabilities](docs/relative.md) | Uniform error O((1 + log t)/√t) and ratio to the normal tail tends to one for every deficit o(t²ᐟ³). Full standard opening with a fixed cube cap | [Lean theorem](DoubleSix/WarpLimit.lean) |
| [All standard match scores](docs/point-prices.md) | [Combining scores and comparing caps](docs/concatenation.md). Integer dyadic bounds without parameters, sharper comparison at the post-Crawford rate. [Common rate for sublinear opposing scores](docs/strips.md) | [Integer endpoints](DoubleSix/FairCount.lean), [simultaneous score bounds](DoubleSix/RaceFloor.lean), [reader](src/match_bounds.py) |
| [One original checker, any fixed opposing score](docs/strip-limits.md) | Exact leading coefficient, eventual optimal policies for all boards and stakes. [Finite bounds](docs/strips.md#one-original-checker-each-all-scores) apply even before stability | [Policy charts](certs/profiles/), [checks](benchmarks/check-strips.txt), [reader](src/strip_query.py) |
| [One original checker, any one- or two-away score](docs/series.md) | Exact match values, checker and cube actions on all 601 boards. One common policy from 33-away, with a strict switch at 32 | [Finite replay](benchmarks/post-replay.txt), [Lean propagation](DoubleSix/Stationary.lean), [query](src/post_query.py) |
| [One original checker, all three-away scores](docs/third.md) | Complete checker and cube policies. Last strict switch at 173,637 on a reachable board | [75,806-byte trace](certs/three.plan), [all-score replay](benchmarks/check-three.txt), [Lean induction](DoubleSix/Forced.lean) |
| [One original checker, all four-away scores](docs/fourth.md) | Complete checker and cube policies. Last strict switch at 134,525 on the same board | [71,514-byte trace](certs/four.plan), [joint replay](benchmarks/check-four.txt), [Lean induction](DoubleSix/Coupled.lean) |
| [Hypergammon matches through three](docs/chapters.md#hypergammon-through-three-match-points) | Exact checker and cube policies across 238,600,590 contextual positions. Match probability widths ≤2⁻⁵⁰ | [Replay](benchmarks/sharp-ch3match.txt), [archive](certs/ch3match/), [opening identity](benchmarks/first-take.txt) |
| [Two-original-checker matches through eleven](docs/chapters.md) | Exactly optimal checker, offer and response policies across 710 score and cube contexts. Signed widths ≤132/2⁵⁶ | [Openings](certs/ch2eleven/openings.csv), [replay](benchmarks/sharp-ch2eleven.txt), [compressed through five](certs/ch2match/) |
| [Last three of fifteen through cube 64](docs/chapters.md#last-three-of-fifteen-through-cube-64) | Exact actions over 206,787,178 contextual prices, width ≤248/2⁵⁶. At 31 centered positions the cap reverses the reply to a strict double | [Replay](benchmarks/sharp-ch3late.txt), [comparison](benchmarks/cap-difference.txt) |
| [Capped Hypergammon money play](docs/chapters.md#capped-hypergammon-money-play) | Exact policies across 206,787,178 contextual positions through a 64 cube. Width ≤196/2⁵⁶. Same 15 unique opening endpoints under Jacoby | [Replay](benchmarks/sharp-ch3money.txt), [archive](certs/ch3money/), [openings](certs/ch3money/opening.csv) |
| [Two original or last two of fifteen](docs/chapters.md), capped money | Exactly optimal checker and cube play through a 64 cube with and without Jacoby. Width ≤236/2⁵⁶ per stake | [Ordinary and Jacoby](benchmarks/sharp-ch2money.txt), [last two](benchmarks/sharp-ch2late.txt) |
| Two **original** and last two of fifteen, including contact | [Exact rational values](docs/rationals.md) and optimal checker policies for both sets of 106,552 boards. Common scales have 149,758 and 148,842 bits | [Ordinary audit](benchmarks/check-system2.txt) and [last two](benchmarks/check-system-single2.txt) |
| [Four-checker contact archives](docs/fold.md) | All four interval grids, 10,852,357,184 bytes restored from 1,053,518,662. Both digest pairs match | [Original](certs/fw4-fold), [last four](certs/fws4-fold), [decoder](src/factor_fold.cpp), [Lean recovery](DoubleSix/FoldBias.lean) |
| [Four original checkers each](docs/factor.md#exact-policy-and-certified-equity-intervals) | Exact cubeless policy on 339,136,154 boards, signed equity widths ≤33/2⁵⁶. Includes all bar states | [Replay](benchmarks/policy-wide4.txt), [opening prices](certs/opening4.json), [cross-check](benchmarks/embedded4.txt) |
| [Last four of fifteen](docs/factor.md#last-four-of-fifteen) | Exact cubeless and one-point-match checker policies on 339,136,154 boards. Win probability widths ≤33/2⁵⁷ | [Policy replay](benchmarks/policy-wide-late4.txt), [embedding](benchmarks/embedded-late4.txt), [query](benchmarks/last-four-query.txt) |
| [Two away against one after Crawford](docs/late-match.md#last-four-of-fifteen) | Four active per side, 339,136,154 optimal replies and 12,208,901,544 ordered decisions after declining | [Replay](benchmarks/post-wide4.txt), [move change](benchmarks/post-switch4.txt), [formal witness](DoubleSix/SwitchProof.lean) |
| [Contact without the full turn graph](docs/factor.md) | Exactly optimal Hypergammon actions, widths ≤38/2⁵⁶. All 70,693 corrected points agree with the earlier certificate | [Replay](benchmarks/policy-wide3.txt), [Lean optimizer](DoubleSix/Factor.lean), [comparison](benchmarks/factor-cross.txt) |
| Two and three **original** checkers each, including contact | [Exactly optimal policies](docs/exact-play.md), 106,552 and 7,953,353 cubeless values with maximum interval widths 120/2⁵⁶ and 116/2⁵⁶ | [Independent streaming replay](src/check_contact.cpp), [Hypergammon log](benchmarks/audit3.txt) |
| Up to three original or three left, unlimited cube | Exact decisions at all four rights and safe play from every root. Width ≤126/2⁵⁶ | [Proof and verifier](docs/safe-money.md) |
| One to three original checkers, unrestricted cube | For three, 31,813,412 normalized fields, width ≤122/2⁵⁶ per stake. [Unique normalized values](docs/unlimited.md) under personal limits. Finite-horizon security against arbitrary opponents | [Scope and proof](docs/stakes.md), [verification](benchmarks/check-live3.txt) |
| Up to three **left** per side in standard play, including contact | [Exact checker choices](docs/exact-play.md) on 7,953,353 cubeless or one-point-match endgames, width ≤123/2⁵⁶ in signed payoff | [Replay](benchmarks/check-single3.txt), [overlap checks](benchmarks/overlap.txt) |
| Standard two-away versus one-away with both sides off the gammon | [Crawford and post-Crawford formulas](docs/late-match.md) at any checker count. Every checker and cube choice with up to three left, including after a declined offer opportunity | [Lean](DoubleSix/Scores.lean), [all-roll check](benchmarks/post-certified.txt) |
| [Unlimited money without the full turn graph](docs/center-rights.md) | Exact normalized actions at all rights with three original or last three, independent replays at widths ≤126/2⁵⁶ | [Reader](src/right_policy.py), [containment](benchmarks/rights3-inclusion.txt) |
| [Alternating cube bounds](docs/rights.md) | One endpoint per owned right. Closed regions by off count, arbitrary finite trajectories, no uniqueness assumption | [Lean](DoubleSix/OwnedUpdate.lean), [Hypergammon step checks](benchmarks/rights3-step.txt) |
| [Images of legal hits](docs/hit-cache.md) | Exact characterization for any checker count. All 641,812,092 four-checker hits tested against the sparse addresses | [Lean](DoubleSix/HitTarget.lean), [native audit](benchmarks/check-hit-cache.txt) |
| [Four original checkers, owned money cube](docs/drift.md#four-original-checkers) | 678,272,308 normalized prices. Width ≤62/2²⁷, contraction ≤100/101 in the box, two finite guarantees | [Independent prices](benchmarks/check-rights4.txt), [independent weights](benchmarks/check-drift4.txt) |
| [Weight and residual test](docs/drift.md) | A single perturbed roll bounds all retained moves. Hypergammon contraction factor ≤78/79 inside the checked box | [Lean](DoubleSix/DriftGlobal.lean), [independent replay](src/check_drift.cpp) |
| [Global enclosures for the unlimited cube](docs/corridor.md) | Strict comparison along one line segment. All one- and two-checker domains, at most two preliminary sweeps | [Lean implication](DoubleSix/RayGame.lean), [independent numerical replay](benchmarks/corridor-check.txt) |
| [Exact recovery by policy elimination](docs/pivot.md) | No search over price vectors, positive pivots in every sufficiently late trial, certified early acceptance | [Lean solver](DoubleSix/CashEngine.lean), [canonical solver](DoubleSix/CashKeys.lean), [four-state execution](benchmarks/pivot-lean.txt) |
| [Single-pass controller and uniform tails](docs/sweep.md) | One sequence of charged sweeps, explicit geometric error for every opponent and a four-state test game with a strict gap | [Lean controller](DoubleSix/CashRapid.lean), [test proof](DoubleSix/CashQuarterResult.lean), [execution](benchmarks/quarter-lean.txt) |
| [Exact rational security algorithm](docs/cash-code.md) | Terminating search for both policies and the local saddle test on standard boards. Impractical at full size | [Lean program](DoubleSix/CashCode.lean), [trace and cube decisions](DoubleSix/CashTrace.lean) |
| [Ordinary center determines every money right](docs/center-recovery.md) | Isometric fixed-point reduction, two limiting center games and a uniqueness test using only centered cap values. Lossless reduced-game reconstruction | [Bijection](DoubleSix/CenterLift.lean), [global test](DoubleSix/CenterTest.lean), [decoder checks](benchmarks/center-codec-check.txt) |
| [High stakes and cap convergence](docs/large-stakes.md) | For either certified controller, an explicit moment above one and a uniform bound on large payments. Geometric convergence to each of the two owned cap limits | [Payout tails](DoubleSix/CashMoment.lean), [two cap bounds](DoubleSix/CashCapSpeed.lean) |
| [Attainable money guarantees, all fifteen](docs/attainment.md) | Both prices attained safely against arbitrary opponents, including the opening and mid-turn roots. A saddle exists at each root exactly when its two prices agree | [Lean theorem](DoubleSix/CashPhases.lean), [safe opponents](DoubleSix/CashEntryClip.lean) |
| [Alternating stake caps](docs/cap-parity.md) | Post-take prices under the two cap parities converge monotonically to opposite extremal values. Convergence of all first take prices is equivalent to uniqueness | [Lean](DoubleSix/CapUnique.lean) |
| Normalized unlimited money equations, all fifteen | [Total exact algorithm for both extremal solutions](docs/extremal.md), with and without Jacoby. Uniqueness decidable in principle, open computationally | [Lean search and decision theorem](DoubleSix/Extremal.lean) |
| [All forced passes in standard money play](docs/pass-block.md) | Closed form even at multiple local roots. Both extremal guarantees recoverable from one player's on-roll bar prices. Through two active checkers, four safe charts in 425,488 compressed bytes | [Lean elimination](DoubleSix/StaticLimit.lean), [restart proof](DoubleSix/BarSeeds.lean), [archive](certs/pass), [full replay](benchmarks/pass-replay.txt) |
| [Potential local security gaps](docs/local-gap.md) | Only three blocked-face pairs can admit multiple prices with moving exits fixed. A local spread certifies a global gap, including at ordinary center | [Board proof](DoubleSix/ConeBoard.lean), [interval test](DoubleSix/ConeIntervals.lean), [rational reader](src/local_gap.py) |
| [Symmetric five-point closures](docs/dance.md) | With the cube, rolling preserves the best guarantee on 52,956 static standard boards. Strict take on 9,624 of them. Exact formulas from entry-roll prices | [Lean roll](DoubleSix/DancePhysical.lean), [reply](DoubleSix/DanceTake.lean), [saddle test](DoubleSix/DanceCriterion.lean), [census](benchmarks/dance/census.txt) |
| Ownership and uniqueness, all fifteen | [Ownership difference ≤½ stake and a necessary uniqueness test](docs/obstruction.md) at two reachable symmetric positions. The strict test remains open | [Comparison](DoubleSix/Premium.lean), [24-turn proof](DoubleSix/Standoff.lean), [22-turn proof](DoubleSix/Middle.lean) |
| Standard money without a cube cap | Two reachable profiles have no ordinary expectation, including [one checker left and pure play](docs/last-checker.md) | [Constructive argument](docs/theory.md), [Lean prefix and dance counts](DoubleSix/Money.lean) |

Coverage counts are normalized static positions, including positions whose reachability from the opening is unknown. The numerical certificates outside the small Lean replay rely on ordinary execution. The [sorted search](DoubleSix/Compact.lean) proves computability for capped money and fixed match-score layers. The [exchange theorem](DoubleSix/Fair.lean) gives exactly 50% at every fresh equal-score opening. Its cost precludes obtaining the full numerical policies here. No neural evaluations or rollouts are used as proofs.

## Reproduce

Run from this directory. Use Linux little-endian x86-64, Python 3.11 or later, a C++20 compiler supporting 128-bit integers, OpenMP, Make, xz, Zstandard and OpenSSL development headers, and Lean 4.19.0 with Lake. No Python packages are required. The Lean and Mathlib revisions are pinned. The default native flags target the build computer. Override with `PAR=-fopenmp` to omit native CPU tuning. Choose parallelism with `OMP_NUM_THREADS`.

```sh
make test                 # rules, small certificates, restart and corruption checks
make static-rank          # numerical ranking, both domains
make verify-sweep N=5     # 523,562,524 exact race fields
make reduced              # regenerate and compare both reduced contact games
LEAN_NUM_THREADS=1 make proof # lake build, allow 10 GiB, may compile Mathlib
make exact                # regenerate and independently replay time15 and win1,2,6
make verify-precise N=15  # full exact cubeless replay, allow 16 GiB RAM
make verify-races         # all 2,351,704 exact race values
make verify-vault N=6     # two-pass exact money arithmetic including Jacoby
OMP_NUM_THREADS=4 OMP_WAIT_POLICY=PASSIVE make verify-vault N=15 VAULT_MEM=15100
make verify-cube6         # 3,407,716 exact six-point race fields
make unpack-races4 verify-races4 # 41,909,404 exact values, 1.34 GB on disk
make verify-fine N=2      # exact money decisions and safety test
make verify-fine N=3      # Hypergammon, 1,145,282,832 ordered checker choices
make verify-fine VARIANT=late N=2 # last two of fifteen
make verify-fine VARIANT=late N=3 # last three of fifteen
make verify-one-live      # exact unlimited money and unilateral stake bound
make verify-weights N=3   # unconditional cutoffs and uniqueness
make check-third          # three-away, every opposing distance
make check-fourth         # through four-away, every opposing distance
make test-critical        # integrated race and critical-score examples
make test-decay           # rate intervals using 155 geometric score plans
make check-strips         # all fixed opposing scores, eventual play
make check-second         # infinite two-away family including redoubles
make check-post           # infinite one-away family, including Crawford
make verify-mini          # money through 64, Jacoby through 64 and matches through five
make verify-chapters CHART=ch2match # two-original matches through five
make verify-chapters CHART=ch2money # two-original, cap 64
make verify-chapters CHART=ch2late  # last two, cap 64
make renew                # generate exact cubeless one-man values again
make verify-live N=3      # cube bounds, expected stake and win ranks
make verify-single        # up to three active per side of the standard fifteen
make verify-system        # exact 2-original rational values, including contact
make verify-system MODE=single # exact last-two rational values, including contact
make verify-policy N=3    # Hypergammon intervals and exact optimal checker play
make reproduce-factor3    # Low-memory Hypergammon recomputation. Requires AVX-512F
make unpack-factor4       # Recover from the compressed four-original archive and check
make reproduce-factor4    # Four original checkers, AVX-512F and 16 GiB available
make unpack-late4         # Decode both grids and independently verify the policy
make reproduce-late4      # Last four of fifteen, includes independent action checks
make verify-policy MODE=single N=3 # same for the last three of fifteen
make verify-post          # same checker chart, post-Crawford cube and checker choices
```

Use `make races`, `make mini` and `make contact N=3` to regenerate the larger files. Use `python3 archive/fetch.py` to retrieve locally the referenced copyrighted rules. The checked six-point matrix takes 11,778,326,784 bytes on disk. The repository carries its exact generator and digests. Allow at least 16 GiB memory and 13 GB free disk for the following commands and run them separately from a cold Lean build.

```sh
make matrix
make verify-matrix
sha256sum -c certs/home.sha256
# After interruption with a completed checkpoint, replace make matrix by
# OMP_NUM_THREADS=3 build/bounds 15 build/b15.bin resume
```

## Query

Enter distances from **each player's own bear-off**, with 25 for the bar. A slash in the returned trace separates source and target, and 0 means off. For the exact race below the optimal centered-cube action is double/take. The roll argument also shows how to play after a roll.

```sh
python3 src/lone.py 13 13 --dice 1 6  # last checker on each side
make score-table         # 625 score pairs and rejection tests
python3 src/envelope.py 17 2
python3 src/match_bounds.py 17 2 --combine --exact  # standard, both scores are points to go
python3 src/third_query.py 173637 --board 9 10 --dice 2 1
python3 src/third_query.py 134525 --four --board 9 10 --dice 2 1
python3 src/race_query.py 6,6 6,6 --cube center --dice 2 1
python3 src/check_mini.py certs/match5.xz --length 5 --context 3 2 0 1 0 --position 24 24 --dice 6 3
# After make verify-chapters CHART=ch2match
python3 src/score_query.py build/ch2match --away 3 1 --post --opening --dice 6 3
# After make verify-system
python3 src/exact_query.py contact --opening --export build/rational.txt
# After make verify-policy N=3
python3 src/policy.py contact 3 15,17,24 13,13,23 --dice 4 2
# After make verify-post
python3 src/late_match.py post trailer 6,6 6,6 --declined --dice 2 1
# After make verify-fine N=3
python3 src/safe_policy.py live 3 15,17,24 13,13,23 --cube jacoby --dice 4 2
# After make verify-live N=3
python3 src/live_query.py 3 build/live3.audit 15,17,24 13,13,23 --cube jacoby --dice 4 2
# After make matrix
python3 src/query.py home 15 build/b15.bin 6,6 6,6 --dice 2 1
```

In the interval query, “choose” maximizes the guaranteed lower endpoint. “Excluded” has a strictly worse upper endpoint. “Unresolved” is a competitor the error bars do not separate. Multiple traces leading to the same board are equivalent. Check the certificate before relying on any raw query.
