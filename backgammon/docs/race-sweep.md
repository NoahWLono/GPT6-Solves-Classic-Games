# Exact 24-point race sweeps

Both sides have borne off and are separated. There is no future contact, so no extra awards. The cube may redouble without an external cap. Its value is finite because the pip total strictly decreases. See the [equations](cube.md), the [formal game](../DoubleSix/OpenRace.lean) and the [storage proof](../DoubleSix/Window.lean). The normalized prices returned here are for the game at hand, without match effects.

## Index and frontier

Pad a side with zeros to n remaining slots and sort the distances \(0\le x_1\le\cdots\le x_n\). The colexicographic rank is
\(i=\sum_{k=1}^n\binom{x_k+k-1}{k}\).
Rank zero is the terminal side. The largest allowable opposing ID is
\(F(i)=\binom{n+24-x_n}{n}-1\).
Thus F is nonincreasing, and \(j\le F(i)\) iff \(i\le F(j)\). Every play reduces the roller's rank. Each roll admits at least one legal action. The parent relation used for storage is the union over all dice and all possible endpoints.

For \(1\le i\le\binom{n+12}{n}-1\), first compute \(X(i,j)\) for \(i\le j\le F(i)\), then \(X(j,i)\) for \(i<j\le F(i)\). Every ordered live pair occurs exactly once. The first group reads only prior entries \(X(j,k)\) with k<i. The second reads \(X(i,k)\) for k<j. These come from previous stages or the just-completed first group. The two groups are individually parallel.

**Suffix pruning.** After stage i retain an old column k≤i only for

\[
             i<j\le F(t),\qquad
 t=\min\{r>i:\text{k is a child of r}\}.
\]

An absent parent permits discarding the entire column. If an unprocessed row r ever needs \(X(j,k)\), its compatibility with j requires \(j\le F(r)\le F(t)\). Terms used while building the reverse half of a stage also have that property. Both new and old stored entries satisfy the invariant by the [Lean induction step](../DoubleSix/Window.lean). This theorem is parameterized by decreasing IDs, symmetric compatibility, and a Bellman recurrence depending only on actual children. It does not establish that a particular native memory address was used.

The schedule need only consider parents through farthest point 12. If there is no further parent in that set, use the conservative upper endpoint for farthest point 13. This retains some extra entries but cannot discard an input. At a given stage only columns whose final parent in a farthest-point class has just run can lose their upper ends. Both implementations discard consumed prefixes in page groups. Unused far-distance move pools are released as the compatibility limit falls.

## Arithmetic

X has four fields in the order cubeless, opponent-owned, centered, self-owned. Centered Jacoby and ordinary centered agree because all results are singles. Store \((1+E)/2\), where E is the signed equity per unit stake. On taking, use twice the signed opponent-owned value, bounded above by the signed pass value 1. After conversion, the offer is \(\min(1,2X_{\rm opp}-1/2)\). Optimize separately against the corresponding raw roll value in each right. Replies must compare the actual unbounded take result to passing.

Let h(i) be the longest number of checker turns on one side, determined from every endpoint in the graph, independent of policy. The total number of remaining rolls is bounded by \(2h(i)\) in **both** groups at stage i. Induction gives a denominator dividing \(36^{2h(i)}\), since each roll averages over 36, an accepted double is determined from the current opponent-owned roll result, and the constant 1/2 divides a single power of 36. The maximum h(i) for the smaller ordinal in a six-left pair is 25. The public scale \(36^{54}\) leaves slack. The producer uses \(\lceil 2h(i)/3\rceil\) limbs of radix \(36^3\), the replay \(\lceil h(i)/3\rceil\) of radix \(36^6\). In either representation the top digit may equal the radix for price exactly 1. Code checks reject inexact divisions and nonzero discarded digits.

The [producer](../src/race_sweep.cpp) obtains distinct endpoints by composing [one-die graphs](../src/race_graph.hpp) with terminal padding. It minimizes opposing prices, divides the unnormalized sum by 36 and borrows when complementing. The [replay](../src/check_race_sweep.cpp) enumerates sides independently, uses a map on literal distances, and filters reachable traces by maximum usage and then higher die. It maximizes the opposing loss, normalizes before division, minimizes loss against the offer, and converts back to the public scale. It computes its own last-parent schedule. Both implementations are native C++ and use SHA-256 commitments. Neither is a Lean circuit proof.

## Format and data

The optional raw dump writes 144 bytes per pair, in the two groups of each stage above. For each of 18 digits, most significant first, it writes four little-endian uint16s in field order. For each field the integer obtained in radix 46,656 equals \(36^{54}X\). A `.rows` file concatenates one binary 32-byte SHA-256 per stage, over the corresponding canonical raw bytes. A hash is only a commitment. The verifier actually recomputes every field. In [comparison with previous files](../src/compare_sweep.cpp), the old row order already puts terms of any given stage in the right order, so one incremental digest per stage suffices without writing a second square array.

| Remaining cap | Pairs | Producer | Independent replay | Prior table |
|---|---:|---|---|---|
| 3 | 587,926 | [Log](../benchmarks/sweep3.txt) | [2,351,704 fields](../benchmarks/check-sweep3.txt) | [All agree](../benchmarks/compare-sweep3.txt) |
| 4 | 10,477,351 | [Log](../benchmarks/sweep4.txt) | [41,909,404 fields](../benchmarks/check-sweep4.txt) | [All agree](../benchmarks/compare-sweep4.txt) |
| 5 | 130,890,631 | [Log](../benchmarks/sweep5.txt) | [523,562,524 fields](../benchmarks/check-sweep5.txt) | [Stage commitments](../certs/sweep5.rows) |

At five left, 36,761,871 strict centered doubles, 35,264,496 strict redoubles and 31 exactly marginal replies were found. In [one query](../benchmarks/sweep5-example.txt), 1,3,5,6,9 versus 1,4,5,7,11, double/pass earns one stake. The roll value is 5127811536938777593/5997013881313296384.

The [memory planner](../benchmarks/race-plan.txt) omits graph, scratch and page granularity. At n=6, all four active fields peak at 13.58 GB, reduced from 15.36 GB before suffix pruning, and 14.17 GB for the separate loss-based verifier. For n=7 the first implementation would need about 118 GB, before any overhead.

## Reproduction

```sh
make test-sweep
make sweep N=3 DUMP=dump
make verify-sweep N=3
make sweep N=4
make verify-sweep N=4
make sweep N=5
make verify-sweep N=5
make compare-sweep
make build/race_plan
build/race_plan 6 12 16
build/race_plan 6 12 32
python3 src/sweep_query.py 6,6 6,6 --dice 1 2
python3 src/sweep_query.py 1,1,3,5,5,6 1,1,2,4,7,8 --dice 4 5
```

The [query](../src/sweep_query.py) either uses a raw dump or generates a closed union of descendant cones. The latter compacts both the ordinal list and the compatibility cut points. The reference rules on the original checker lists independently verify every root endpoint and roll choice. Use `--all` to list tied paths, `--cube off` for cubeless play and `--dump build/sweep3.full --n 3` for random access to the three-left dump. The [six-left example](../benchmarks/race-example.txt) shows a double/pass. On a hypothetical 4–5 played without doubling, 5/1 5/off is optimal. After a hypothetical take, the first reported play instead moves 6/2 5/off. The query includes off-path decisions for strong play.

```sh
build/race_sweep 4 build/cut4 stop=494
build/race_sweep 4 build/cut4 resume
cmp build/cut4.rows certs/sweep4.rows
```

A checkpoint stores the surviving suffixes and a checksum. Restore reconstructs the index, graph and cut limits and removes uncommitted output suffixes. Use the same dump flag throughout. Verify the final commitments separately. [Two restarts and a negative test](../benchmarks/race-restart.txt) and [cone comparisons and three negative tests](../benchmarks/race-cones.txt) cover these procedures on small cases.
