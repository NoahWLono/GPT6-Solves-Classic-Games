# Centered and owned money calculations without a full move graph

[Normalized money equations](unlimited.md) measure expected points **per current stake**. A is the value to the roller with the opponent owning the cube. B describes roller ownership. The first offer, if taken, moves to A on the same board. At center write C for the ordinary value and J for the Jacoby value. In both cases

\[
       X=\max\{R_X(X),\min(1,2A)\}, \qquad X=C,J .
\]

A voluntary roll keeps the cube centered. Its terminal awards include gammons and backgammons for C, and only singles for J. Once both sides have borne off, C and J coincide. Offering and passing earn the same amount in both versions. An opening throw is mandatory and restricts the roll distribution to unequal dice. Use the centered checker policy after that throw.

## Bounds and comparisons

Use [alternating owned calculations](rights.md) followed by the [weight tests](drift.md). In addition to containing all global solutions, the coarse box must be invariant, as checked by recomputing each extremum. Contraction gives uniqueness in that box. Intersecting with the higher precision enclosure narrows it. Every directed sweep from the coarse bound still encloses the value on the corresponding side, even when its grid changes. As an alternative check, verify inclusion of the invariant fine box in the coarse box and apply existence on the smaller box. An invariant box by itself does not exclude a different solution outside.

With A known, two centered solutions can differ after one step by no more than the worst expected difference on successors of a voluntary roll. An offer contributes zero discrepancy. The uniform checker survival bound therefore proves uniqueness on iterating this estimate. This also works for a subgame closed under checker play. For an enclosure use a lower endpoint of A on downward steps, the upper endpoint on upward steps. The independent audit checks both directed inequalities with these endpoints. The verified upper and lower barriers enclose the value even if the owned interval has positive width. For small populations the earlier [full graph argument and safe strategies](safe-money.md) give an independent route to the same values.

The [center producer](../src/factor_center.cpp) keeps A as its lower word plus one byte of width. The DSC1 file has an eight-word little-endian header with magic 0x31435344, population, last-checkers flag, iteration, unit, side count, live count and right (2 ordinary, 3 Jacoby). The remaining words are in [DSR1](rights.md) order, with only one right. Jacoby retains the original scale and bias. The [native verifier](../src/check_rights.cpp) takes both A files and independently checks the terminal awards, checker averages, offer prices and a full set of action comparisons.

Use fresh flags in each [sparse replay](rights.md#exact-comparisons-inside-a-narrow-table). For a centered proof retain the owned prices as inputs and use right 2 or 3 in the point keys for the additional field. Each proof file stands on its own interval inputs. A point in a different proof is not presumed. [The reader](../src/right_policy.py) uses the same ordering of successor prices and recovers an actual legal checker trace. It reports the maximizing decisions of the normalized equations. For unlimited play against an arbitrary opponent, monitoring and a bounded fallback are additional parts of the [security strategy](safe-money.md#why-an-adversary-cannot-make-the-payoff-undefined).

## Three checkers on the full board

All rows use 7,953,353 live pairs each. An overlap counts a board and unordered roll for which a checker comparison needed further work. All replayed decisions passed. The width column is the maximum interval width times \(2^{56}\). Two owned widths are listed in A, B order.

| Population and right | Width | Overlaps | Derived points | Distinct affine equalities |
|---|---:|---:|---:|---:|
| [Original, A and B](../benchmarks/rwlive3.txt) | 59, 66 | 1,436,561 | [126,322](../benchmarks/rwlive3-exact.txt) | 2 |
| [Original, ordinary center](../benchmarks/rclive3.txt) | 68 | 709,508 | 59,123 | 2 |
| [Original, Jacoby center](../benchmarks/rcjac3.txt) | 68 | 3,974,725 | 25,470 | 880 |
| [Last three, A and B](../benchmarks/rwlate3.txt) | 43, 48 | 746,517 | [77,663](../benchmarks/rwlate3-exact.txt) | 104 |
| [Last three, either center](../benchmarks/rclate3.txt) | 126 | 270,020 | 20,281 | 104 |

The reduced original population describes Hypergammon. Last three means each player has borne off at least twelve of the usual fifteen. These are independent replays of previously solved domains. The new method avoids storing the complete graph of turns. A [separate containment check](../benchmarks/rights3-inclusion.txt) found zero violations across 63,626,824 endpoints. Resource logs for each file include CPU time, memory, board coverage and SHA-256 digests. The small [restart and fault tests](../benchmarks/center-test.txt) include mismatched scoring, in-range price corruption and terminal examples.

## Reproduce

Run `make test-center`. The producer requires AVX-512F. Use the [coarse calculations and weight replay](drift.md#experiments) first, with bases `build/dr3` for original or `build/drl3` for last three. These commands illustrate last three.

```sh
make build/factor_rights build/factor_center build/check_rights build/right_proof
export OMP_NUM_THREADS=1 OMP_WAIT_POLICY=PASSIVE
a=rwlate3
c=rclate3
build/factor_rights 3 build/$a 194 pair wide from=build/drl3.last late
build/check_rights 3 build/$a wide flags=build/$a.flags late
python3 scripts/right_inclusion.py build/drl3 build/$a
zstd -dc certs/drift/$a.points.zst >build/$a.points
build/right_proof 3 build/$a build/$a.flags verify build/$a.points late
build/factor_center 3 build/$a build/$c 240 wide pair late
build/check_rights 3 build/$c wide owner=build/$a flags=build/$c.flags late
zstd -dc certs/drift/$c.points.zst >build/$c.points
build/right_proof 3 build/$a build/$c.flags verify build/$c.points center=build/$c late
python3 src/right_policy.py build/$a 15,16 16,22,23 --center build/$c --dice 6 1
```

For the original game use `a=rwlive3`, `c=rclive3`, `from=build/dr3.last` and omit `late`. For Jacoby reuse that owned result and add `jacoby` to the three centered native commands with `c=rcjac3`. Use `make` in place of `verify` as the fourth positional argument to generate points anew. Supply `--right self` or `--right opponent` for an owned price, or `--opening` with centered input and no sides for the fresh reduced game.

The mathematical comparison rules are independent of the producer. Native evaluation and file handling remain outside the Lean kernel. The Lean [owned error theorem](../DoubleSix/DriftGlobal.lean) concerns a trajectory and inequalities on the mathematical model. It does not parse these files.
