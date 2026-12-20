# Exactly optimal money decisions with a bounded fallback

These results concern reduced domains with a fully live doubling cube. Neither a finite common stake cap nor an assumption of integrability for all strategy pairs is used. Define a safe strategy for one player to mean a rule for which final stake has uniformly bounded expectation over **all** opposing strategies. Every strategy with a fixed finite personal limit is safe. Some strategies in this paper can double indefinitely on rare paths.

**Result.** From every pre-roll position in the following charts, either player's prescribed strategy is safe and secures the exact normalized value against every opposing strategy. Thus there is an attained saddle value over the two safe classes. The finite personal-limit lower and upper values also equal it. An unrelated unrestricted pair may still have undefined payoff. The [last-checker example](last-checker.md) applies even to single wins.

| Domain | Boards | Fine width in units of 2⁻⁵⁶ | Cutoff H | Peak weight | Checks |
|---|---:|---:|---:|---:|---|
| One original | 601 | 80 | 33 | 17 | [decisions](../benchmarks/check-fine-live1.txt), [weight](../benchmarks/check-broad-live1.txt) |
| Last one of fifteen | 601 | 80 | 36 | 15 | [decisions](../benchmarks/check-fine-late1.txt), [weight](../benchmarks/check-broad-late1.txt) |
| Two original | 106,552 | 126 | 119 | 43 | [decisions](../benchmarks/check-fine-live2.txt), [weight](../benchmarks/check-broad-live2.txt) |
| Last two of fifteen | 106,552 | 119 | 120 | 36 | [decisions](../benchmarks/check-fine-late2.txt), [weight](../benchmarks/check-broad-late2.txt) |
| Three original (Hypergammon) | 7,953,353 | 122 | 172 | 72 | [decisions](../benchmarks/check-fine-live3.txt), [weight](../benchmarks/check-broad-live3.txt) |
| Last three of fifteen | 7,953,353 | 117 | 167 | 65 | [decisions](../benchmarks/check-fine-late3.txt), [weight](../benchmarks/check-broad-late3.txt) |

In the last-three standard slice the verifier checked 1,145,282,832 ordered choices including the two equivalent centered rights. Of 23,860,059 possible offer decisions, 6,193,509 result in an offer. There are 6,518,170 takes among 7,953,353 distinct response states. Because all players have already borne off, Jacoby changes no payment in this slice. The 115,973 point rows and 312 affine identities resolve all overlapping choices. The [compressed supplement](../benchmarks/archive-late3.txt) occupies 104,344,536 bytes plus hashes. The replay took 221.1 CPU seconds for the fine check.

For Hypergammon the replay covered 1,145,282,832 ordered checker choices across four rights. It found 6,514,020 offers among 23,860,059 decisions and 5,081,042 takes among 7,953,353 distinct response states. The 2,425,630 overlaps are counted by unordered roll and right. Adding 204,734 exact point rows left 884 distinct successor comparisons. Each was an affine identity, including 880 at Jacoby center. The final replay took 254.9 CPU seconds and 1,008,548 KiB peak RSS, excluding coarse reconstruction and weight verification. The [compressed supplement](../benchmarks/archive-live3.txt) is 134,136,068 bytes plus hashes.

The exact Bellman selectors are valid everywhere, including at checker decisions after a declined double and response nodes after an inferior offer. To obtain safety, play them until a specified departure by the opponent. The strategy then permanently uses a finite-horizon continuation. This is a guarantee from each queried root. A continuation after that switch may be suboptimal if considered as a fresh subgame. We do not claim a single safe subgame-perfect strategy on those histories.

## First certificate, enclosing all fixed points

For the notation and proof see [the two limits](unlimited.md). Use a coarse scale B=2²⁸. Reproduce H steps independently from the trivial interval [−3,3], outward rounded. Let l,u denote these endpoints in **real** stake units. The largest width w is at most 128/B. The reconstruction proves both that all normalized fixed points are inside the box and that the H-turn policies secure its endpoints against arbitrary strategies. It also checks terminal scoring. Use signs of the roller for all expressions below.

For each right r let [aᵣ,bᵣ] be the interval for rolling now from this box, before any additional rounding. For a given roll, retain every successor t whose lower endpoint is at most the least upper endpoint plus m=256/B. Swap rights on the successor. At the roller-owned right retain the following branches, with D(x)=min(1,2x).

* Keep a voluntary roll when b₁+m ≥ D(a₀).
* Keep an offer when D(b₀)+m ≥ a₁.
* Keep an offer followed by a take only if that offer is retained and 2a₀ ≤ 1+m.

Right 0 means opponent ownership. After an accepted double the roller uses its right-0 checker move. A pass is terminal. All optimal branches are retained. Every violation of one of these comparisons identifies a decision whose controller loses strictly more than m current stakes relative to its optimal action, evaluated with true continuations. The roll test compares rolling with an offer, the offer test compares offering with rolling, the take test compares taking with passing, and the checker test compares endpoints. After a take a checker error is measured in the larger stake. Keeping the old stake as the unit still gives a valid lower bound on its cost.

Let Wᵣ be the dice average of the largest retained child weight for rolling at r. Terminal weights are zero. Check h₀ ≥ 1+W₀, h₁ ≥ 1, h₁ ≥ 1+W₁ for a retained voluntary roll and h₁ ≥ 1+2W₀ for a retained double and take. The larger retained set implies the earlier uniqueness test. It will also control play up to a switch.

## Second certificate, exact choices

Refine inside the coarse box on scale M=2⁵⁶, taking outward-rounded simultaneous Bellman steps. The producer retains the union over rights of the checker alternatives still competitive in at least one right. The independent verifier regenerates **all** legal moves.

In roller coordinates clip the lower endpoint to at least −1 when the roller has borne off, and the upper endpoint to at most 1 when the other side has borne off. Apply both clips at Jacoby center and throughout the late charts. This is the guarantee from never offering and passing future offers. The verifier checks the resulting box directly. Some entries are replaced by exact points as in the [cubeless certificate](exact-play.md), using D₀=36¹⁰ and integer offsets from the clipped lower endpoint. It recomputes the rolling extremes by exact signed 128-bit arithmetic. For each row denote these by Aᵣ and Bᵣ. At rights r other than 0 the updated endpoints are max(Aᵣ,D(A₀)) and max(Bᵣ,D(B₀)). Check that both remain within the fine box. The largest possible intermediate 216 M D₀ is below 2¹¹⁶.

The new box is compact, convex and mapped into itself by the continuous roller-coordinate operator. There is a fixed point there by Brouwer. Extending both roller identities with opposite signs gives a fixed point of the full normalized operator, which is unique by the first certificate. Therefore the fine box contains the desired value. The calculation does not assume that an inward bias or an approximate midpoint implies enclosure.

For each roll choose the successor minimizing (clipped upper before the point corrections, row ID). Verify its refined upper endpoint is at most every other successor's lower endpoint. If an overlap persists, check equality of the true values by expanding each side as an affine expression, independently validating every choice in the expansion. In that test all unknown continuation variables have their actual successor IDs, and the constant collects all point values. No equalities from the pending list are assumed in this step. Equality of integer coefficient maps and constant terms suffices.

For example, in last-two single scoring compare the roller at (21,25) against (3) to the roller at (25,25) against (4), in opponent ownership. In each case 35 ordered outcomes give −1. The first position's 3-3 and the second's 4-4 both lead to the new roller at (25) facing (13,21). Thus the two equities agree even though the shared child need not have a known short rational representation. The same argument works at both centers.

Take if 2B₀ ≤ 1 and otherwise certify 2A₀ ≥ 1 before passing. Roll if Aᵣ ≥ D(B₀) and otherwise certify Bᵣ ≤ D(A₀) before offering. Every sign comparison here is exact. Together these tests identify true Bellman maximizers and minimizers. The value is rational and can also be specified implicitly by the frozen, rational equations. On the two owned rights invertibility follows from the weighted bound for the retained actions. At center it follows from ordinary stopping upon offer or finish.

## Why an adversary cannot make the payoff undefined

While centered use the certified exact choices. At the first accepted double the stake is doubled once. Begin monitoring at the next owned pre-roll. If the queried root is already owned, begin there. At each owned turn apply all retention tests to the **observed** actions. On the first failure, complete that checker turn and, if play continues, switch to the H-turn policy for the next state. Do not reset H on later departures. At zero remaining turns never offer, pass all offers and use any legal checker play. Before the switch, one's own exact choices always pass the retention tests.

For the expectation argument start in an owned state at stake 1. Let cₙ be the stake at turn n. Write pₙ for its expectation on histories still live and unflagged, weighted by their probability, and qₙ for the analogous expectation of cₙh. At a retained turn multiply by two on a take, and discard all terminal and newly flagged outcomes when evaluating qₙ₊₁. The worst retained expectation is exactly what the weight inequalities bound. Thus

    qₙ₊₁ + pₙ ≤ qₙ,     Σ pₙ ≤ h(initial).

An exit while monitored means termination or the first switch. The stake at exit is at most 2cₙ. After a switch it can grow by at most 2ᴴ. Therefore the expected final stake is at most 2ᴴ⁺¹h(initial), even against an arbitrary history-dependent opponent. The corresponding bound from center is at most 2ᴴ⁺² max h. The bounds are deliberately loose. They imply absolute integrability. The probability of still being monitored tends to zero since stakes never drop below 1.

For either designated follower, measure all values in that player's signs. In a turn with current stake c, compare its expected value after exact continuation with its value before the turn. At every random node the continuation averages exactly. At every decision of the follower its change is zero, and at every opponent decision the conditional change is nonnegative. These differences telescope through the turn. On each failed test the conditional gain is at least m c at the offending decision. The sum of the conditional gains in expectation is at least m c times the probability of a switch. This uses the first failed test at its own decision history, before later dice. A switch costs at most 2w c relative to the true continuation. Since 2w ≤ m, the expected net gain is still nonnegative.

The residual value on histories still being monitored is bounded in absolute expectation by 3pₙ and vanishes. Summing proves exact security. Centered play before monitoring is bounded by the first take, pass or game end and the ordinary stopping estimate. Starting at a known roll or a response uses the same argument from the next pre-roll with the corresponding stake.

[Guard.lean](../DoubleSix/Guard.lean) proves uniqueness from strict coordinate weights and the summability and limiting security result from the aggregate drift, gain and exit inequalities. Translating the per-decision checks to the hypotheses on expectations is the paper argument above. The large finite checks and policy implementation are external to Lean.

## Reproduce and use

    make verify-fine N=2
    make verify-fine N=3
    python3 src/safe_policy.py live 3 15,17,24 13,13,23 --cube jacoby --dice 4 2
    make verify-fine VARIANT=late N=2
    make verify-fine VARIANT=late N=3
    python3 src/safe_policy.py late 3 15,17,24 13,13,23 --cube ours --dice 4 2
    python3 src/safe_policy.py live 2 21,23 20,24 --cube ours --dice 6 5
    python3 src/safe_policy.py late 2 bar,21 3 --cube theirs --dice 3 3

The default is the original population. With VARIANT=late the count is the maximum number still active on each side of a standard fifteen. Run make fine-source N=2 to regenerate refined rows, the expanded weights and the point files, then compare their raw hashes. Verification needs only the shipped archives, build tools, and the independent reconstruction. The archive stores the displacement of each precise lower bound from the coarse lower bound scaled to M, and an eight-bit width. Six byte planes per field are compressed in blocks of at most 524,288 boards, with XOR against ordinary center for the Jacoby field. The point and weight differences are separate XZ files. [Decoder](../scripts/fine_archive.py) and [bit format](../src/finepack.cpp).

[Money.decide, play and advance](../src/safe_policy.py) are the executable policy. Start with remaining=None, the exact phase. Supply the actual successor ID when advancing, including on opponent turns. The Python endpoints method maps IDs to a representative trace. With accepted=True pass the original right to advance, and use right 0 when choosing a checker play after a take. A return value of None means continue exact play. An integer counts the turns left in the fallback, with zero absorbing. In the command line, use --observed ID and --accepted when applicable, then --remaining N as directed. When querying a roll alone after the voluntary cube step, ignore any already skipped opportunity in the monitoring test by starting the API with rolled_start=True. No more queries are needed on a terminal move or a pass. The fallback reconstructs its previous-horizon table on demand using the independent C++ recurrence, which may be slow on a large chart.
