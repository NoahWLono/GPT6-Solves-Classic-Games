# Exact cubeless home-board sweep

Two live sides in their own six-point homes. There are fifteen original checkers per side. The parameter N limits the number **remaining**, so N below 15 implies that all wins are singles. The cap N=15 allows gammons. No backgammon can occur in these positions. There is no cube here. Equity is the expected signed number of points to the roller. The result determines the best way to play a roll, including choices whose only purpose is to win or save a gammon.

## Recursion and memory

Represent a side by the counts on points 1 to 6 in six nibbles, least significant nearest off. Order first by pip total, then unsigned code. ID 0 is empty, and M is the number of sides including empty. Every nonempty endpoint list leads to strictly smaller IDs. For each die, above or equal to the die is playable and only a die above the highest checker forces the highest checker off. [The padding theorem](separated.md) justifies absorbing empty at intermediate steps for computing endpoints.

Shift signed equity by 2, writing X for the result. The fictitious boundary X(a,0) is 0 when a still has fifteen active checkers, 1 otherwise. For a live pair
\[
X(a,b)=4-\frac{1}{36}\sum_{1\le d\le e\le 6}
  (2-[d=e])\min_{c\in E_{d,e}(a)} X(b,c).
\]
The boundary pays for winning on the current turn. An optimal action is any legal trace attaining a minimizing endpoint. Exchanging the players negates signed utility. Since the sum of pip counts decreases on every arc, induction proves both the Bellman value and absence of a profitable deviation, including mixed deviations. There is no distributional approximation.

The [generator](../src/precise.cpp) visits i from 1 to M−1. At stage i the earlier column k retains X(j,k) only for j≥i and only if k can still be a child of some parent ≥i.

1. Compute X(i,j) for every j≥i using only earlier columns, since all children of i have ID below i.
2. Compute X(j,i) for every j>i, using X(i,k) for k<j. Earlier columns supply k<i, and step 1 supplies the rest. Within either step all j are independent.
3. Publish the stage and release obsolete columns and the consumed prefixes of surviving ones.

At most \(\lfloor(M-1)^2/4\rfloor\) live values persist at a cut. The [space planner](../src/frontier.cpp) tightens this using the actual last parents and widths. The variable widths are exact. Let h(a) be the maximum number of turns that side can use before finishing, computed by longest path. In a pair with a rolling, play lasts at most \(\min(2h(a)-1,2h(b))\) turns. Thus the denominator divides 36 raised to that bound, including against arbitrarily poor play. At stage i the two sets of new values both fit a denominator \(36^{2h(i)}\). Discarding any nonzero digit or carrying a remainder out of a final division aborts the calculation.

## Independent replay and data format

The Python [multiset enumerator](../src/verify.py) constructs a graph independently of the C++ nibble move generator. The [second C++ implementation](../src/check_precise.cpp) loads that graph, represents the opposite loss price \(4-X\), maximizes the child's loss price in each roll, divides the sums before normalizing and independently recomputes every exact value. It uses 16-bit digits of radix \(6^6\) and deallocates stripes with munmap. The producer uses 32-bit digits of radix \(36^6\), subtracts before division and discards page ranges with madvise. Replay compares row digests of exact values and the stream of exceptional decisions. In particular it is a full recomputation. A row hash by itself gives no evidence of optimality.

The optional `.full` dump has one 48-byte record for every ordered live pair. Store the integer \(36^{71}X\) in 12 base-\(36^6\) digits, most significant first, each digit a little-endian uint32. The first digit is \(\lfloor 36^5 X\rfloor\). The working columns store only \(\lfloor h(i)/3\rfloor+1\) digits. The remaining digits are exactly zero. Stream each stage i as X(i,j) for j=i,…,M−1 then X(j,i) for j=i+1,…,M−1. The zero-based record offset of X(i,i) is \((M-1)^2-(M-i)^2\). The `.rows` file concatenates one binary SHA-256 per stage over these 48-byte records. An empty `.exceptions` file is meaningful.

For the full domain a raw dump would require 141,334,712,112 bytes. The repository publishes a deterministic regeneration procedure, exact query code and compact commitments instead. The two implementations use ordinary native arithmetic with runtime checks and OpenSSL digests. Their generated data have no Lean kernel replay at this size. The small [one and two](certificates.md) replays do.

## Policy precision

Write \(R=36^{11}\). For a roll with exact minimizing child price x and strictly worse price y, let
\(g=\lfloor Ry\rfloor-\lfloor Rx\rfloor\). Then \(y-x>(g-1)/R\). Tied optimal endpoints are counted separately. The checker measures a lower bound on g over **all** strict deviations. Ignoring a candidate whose leading loss digit is two below that of the best so far is safe because it is already at least \(36^9\) projected units behind. If the best improves, this gap can only increase. A rescan at the final best examines every close strict candidate. The logged minimum is capped at \(36^9\).

Suppose that every Bellman update on the approximate children rounds to the nearest multiple of \(1/Q\), with either tie convention. Its local residual is at most \(1/(2Q)\). Minima, maxima and averaging are nonexpansive in uniform error, so after at most 65 turns each value has error at most \(65/(2Q)\). If \(65R\le(g-1)Q\), comparison of the approximate prices **cannot** select any inferior child. It may choose a different member of an exact tie. The [Lean proofs](../DoubleSix/Grid.lean) establish the local residual theorem, its specialization to home positions, nearest rounding and stability under this inequality. They leave the actual minimum digit gap to the numerical audit.

The baseline uses \(Q=2^{61}\), so only differences of at most four projected units need a ticket. Binary tickets are ordered by stage, then by the pair order above and the roll in lexicographic order. Each consists of the moving, opposing and first optimal endpoint IDs (three little-endian uint16), roll number 0–20 and level (one uint8 each). Level 2 marks the subset with a strict competitor differing in \(\lfloor 36^{17}X\rfloor\) by at most one. The producer tracks the comparisons encountered while scanning. If a close strict competitor appeared before the final price first occurred, the previous incumbent must also have been close at that improvement. A close strict competitor appearing later is compared directly. The independent checker uses its own loss-based screening rule.

## Reproduction

Use Linux, 4 KiB pages, C++20, OpenMP, OpenSSL development headers, Python 3.11+ and Make. Use one sweep at a time. Example with six checkers remaining per side, which also tests agreement with the earlier exact win probabilities under the transform \(X=1+2P\).

```sh
make test-precise
make precise N=6 DUMP=dump
python3 scripts/compare_precise.py
make verify-precise N=6
python3 src/precise_query.py 2,3,4 3,5,6 --dice 6 1
python3 src/precise_query.py 2,3,4 3,5,6 --dice 6 1 --dump build/precise6.full --n 6
```

Without a dump the query computes the union of the two sides' descendant cones up to the stage of the requested pair. The root Bellman equation and all its legal endpoints are cross-checked with the reference rules. Omitting `--dice` returns one legal trace per optimal endpoint for every roll. The example has pre-roll equity 79,273/93,312. Conditional on 6–1, the unique optimal endpoint comes from 2/1 with the 1 and 4/off with the 6, for 9,679/11,664.

A planned checkpoint, here after side 501, can be resumed after later interruption. Use the same checker limit, level and dump flag. The snapshot stores the active frontier with an integrity checksum. It discards incomplete output suffixes on restart. Run the normal comparisons or verifier on completion because the snapshot checksum covers the frontier, not the previously emitted files. Ensure enough spare space to hold both a previous and a temporary snapshot.

```sh
build/precise 6 build/precise6 dump stop=501
make precise N=6 DUMP=dump RESUME=resume
```

## Full arithmetic and policy audit

The [full producer](../benchmarks/precise15.txt) and [replay](../benchmarks/check-precise15.txt) agreed on every stage. For 15, this means all 61,833,936,549 unordered board and dice cases, equivalent to 106,001,034,084 ordered cases with their multiplicities. For the smaller limits every player has already borne off at least one. Ties count unordered board and dice cases in which **distinct endpoints** are both optimal. The last column uses the same conservative depth 65 in every row.

| Remaining cap | Live pairs | Ties | Minimum projected strict gap | Sufficient fractional bits |
|---|---:|---:|---:|---:|
| [6](../benchmarks/check-precise6.txt) | 851,929 | 1,065,746 | 1,451,188,224 | 33 |
| [8](../benchmarks/check-precise8.txt) | 9,012,004 | 5,773,087 | 432,769,529 | 35 |
| [10](../benchmarks/check-precise10.txt) | 64,112,049 | 27,970,273 | 44,001,088 | 38 |
| [15](../benchmarks/check-precise15.txt) | 2,944,473,169 | 535,846,143 | 41,042 | 48 |

Thus every strict mistake in a home-board checker decision costs more than \(41041/36^{11}\) points conditional on the roll. [Grid48](../DoubleSix/Grid48.lean) specializes the Lean stability argument to this measured margin. The theorem requires the audit hypothesis and the stated residual bound. Implement arithmetic over integers with a denominator of \(2^{48}\), exact comparisons and sums, and one nearest rounding per Bellman average. Ties can then be resolved by any fixed order without ever selecting a strictly suboptimal move. At 47 bits this sufficient condition fails. Whether 47 bits actually makes any mistakes is a separate question. The [older grid](../benchmarks/residual.txt) uses less precision and has no such action guarantee.

One [witness](../benchmarks/price-gap15.txt) of the minimum **projected** gap is the 2–1 roll with two sides in their own coordinates

- Roller at 2, 4, 4, 5, 5, 5, 5.
- Opponent at 1, 1, 3, 4, 5 and ten checkers on 6.

The play 5/4 2/off earns exactly \(29081746579/93265559882184385363968\) points more than 4/3 2/off. This does not identify the least true gap among all witnesses with that projection. The nearest-rounding guarantee uses only the lower bound. The comparison illustrates the information that a win-time minimization table or a rollout can miss.

```sh
make precise N=15
make verify-precise N=15
PYTHONPATH=src python3 scripts/price_gap.py
```

The two full passes each used under 15 GiB resident memory. Their recorded wall times of 1,032 and 1,701 seconds exclude the producer's first checkpoint through row 512 and depend on CPU contention. The [commitments](../certs/precise15.rows) plus zero-length exception file and the recurrence are retained. A query does not need a full dump.

**Query optimization.** The descendants of one side form a downward closed subset of the graph. Move the smaller of the two such subsets first, keeping each part internally ordered. No edge runs from the first to the second part. The sweep now stops within the first part and visits at most \(2\min(|A|,|B|)|A\cup B|\) pairs. For the witness there are 43,557 sides in the union and only 711 stages to process. The procedure returns to the original IDs for its answers.
