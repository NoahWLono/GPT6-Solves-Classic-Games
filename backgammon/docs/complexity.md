# Static placement counts and 64-bit indexing

Use distances in each player's own coordinates. The roller or potential offerer is the first player. Normalize which player is on roll before indexing. This identifier covers the checkers alone. Match score, decision phase, rights, stake and any dice still to be played belong in separate fields.

## Which domain?

| With 15 original men per side | Count |
|---|---:|
| Static board, bars and off, no mixed points | 18,528,584,051,601,162,496 |
| Live | 18,528,583,971,150,472,385 |
| Live and unlocked | 18,528,583,971,150,433,019 |
| Also passes the previous-turn test | 18,334,992,034,513,260,059 |
| Capacity of unsigned 64 bits | 18,446,744,073,709,551,616 |

The strong specification includes arbitrary live unlocked placements. A fixed-width label for every such placement needs at least **65 bits**. The excess over 64-bit capacity is 81,839,897,440,881,403 placements. The [Lean pigeonhole argument](../DoubleSix/Capacity.lean) applies even to an encoding allowed to vary with the order of checkers, provided equal codes imply the same placement. There is a constructive matching upper bound.

The [kernel-verified counts](../benchmarks/static-lean.txt) give both numbers. The [specialized theorem](../DoubleSix/Word64.lean) implements the 64-bit code as a bounded natural, proves inversion and collision freedom and checks closure of the domain after every continuing checker turn.

For a search beginning at the opening, one can instead use **64 bits** without a collision. The following necessary condition is useful independently of the counting method.

**Previous-turn lemma.** Suppose the previous mover is still on the bar after a checker turn. In the current player's home at least one of these is true.

* The current player has a made point.
* The previous mover has a checker.

If the trace was nonempty, the previous mover had a barred checker before its last step. The last step must have entered, leaving its destination occupied. If the trace was empty and no point was made, a checker could have entered using the first die. This contradicts compulsory play. The [formal proof](../DoubleSix/Previous.lean) needs no hypothesis on the previous board or optimality of the action. The opening has no barred player. Offers, takes and score bookkeeping leave the checker placement unchanged. A new game resets to the opening. Preserve the roller frame at the response node. The test applies to **turn boundaries**, before the current checker play, including its dice node. Use complete traces as edges. A partial trace with altered checkers is outside this guarantee. The coding domain is an upper bound on the reachable positions. Passing is insufficient to demonstrate reachability.

## Independent counting

The unconstrained expression for n checkers per side, excluding mixed points, is

\[
 \sum_{i+j\le24}\binom{24}{i}\binom{24-i}{j}
         \binom{n+1}{i+1}\binom{n+1}{j+1}.
\]

Here i and j count occupied points. Reserve one man on each occupied point and distribute the remaining men freely over those points, off and the bar. Subtract \(2\binom{n+25}{n}-1\) for finished boards. A mutual permanent lock requires twelve men at home and one on the bar per player. For \(k=n-13\ge0\), place the extras on six home points, bar, off or twelve middle points. Inclusion-exclusion on mixed middle points gives
\(\sum_{r=0}^{\min(k,12)}(-1)^r\binom{12}{r}\binom{19+k-r}{19}^2\)
mutual locks. For smaller n there are none.

A board failing the previous-turn test is automatically unlocked. On the current player's six home points, choose h distinct singles of that player and no opposing checkers. The other eighteen points allow i occupied by the current player and j by the previous player. Reserve one previous checker on the bar. The number removed is

\[
 \sum_{h=0}^{6}\sum_{i+j\le18}\binom6h\binom{18}i\binom{18-i}j
       \left(\binom{n-h+1}{i+1}-[h=i=0]\right)\binom n{j+1},
       \qquad h\le n .
\]

The indicator excludes an all-off current side. At fifteen the result is 193,591,936,637,172,960. The [closed formulas](../scripts/counts.py) and [branch-count implementation](../src/static_rank.py) agree at every checker count from 1 to 15.

## Algorithm

Read points 24 down to 1 in roller coordinates. At each point list all allocations \((a,0)\) in increasing a, then \((0,b)\) in increasing positive b. Finally list the two bar counts in lexicographic order. Infer the number off from each remainder. In the dynamic program retain the two unallocated totals, whether all inspected home points of their owners are made, and for the narrower index whether there is still no witness to the previous-turn condition. At the bar stage exclude finishes and mutual locks. Also exclude a barred previous mover if the enabled test still lacks a witness.

Count the completions of a prefix by summing the counts of its children. The rank accumulates the number of words skipped whenever choosing a branch. The inverse chooses the child whose half-open interval contains the desired offset, then subtracts its start. Zero-length branches have empty intervals. The [Lean code](../DoubleSix/Offset.lean) proves these facts by induction. [Occupancies](../DoubleSix/Fits.lean), [checker conservation](../DoubleSix/Bags.lean) and [placement validity](../DoubleSix/Placement.lean) connect the grammar to the rule lists. [Inversion](../DoubleSix/Inverse.lean) recovers checkers up to permutation. [Integer checks](../DoubleSix/RankCount.lean) replay local sums with kernel reduction. Packed candidate table entries are hints verified against the recurrence.

A board of P points with n men uses \(O(Pn^2)\) counts and \(O(Pn^3)\) additions and branch offsets. These are operations on integers up to the size of the answer. The [C++ implementation](../src/static_rank.hpp) precomputes offsets. It looks up each point in constant time for rank and uses binary search for unrank. The bar list takes at most \((n+1)^2\) comparisons for rank. [Benchmarks](../benchmarks/ranking.txt) include all indices through two checkers, comparisons to Python for all limits, one million pseudorandom round trips in each full-size mode, and branch boundaries at \(2^{64}\) for the wide mode. The C++ and Python implementations are independently tested. The Lean code is a separate implementation.

```sh
make static-rank
python3 src/static_rank.py --index 18446744073709551616
python3 src/static_rank.py --after --board 6,6 6,6
echo 0 | build/static_rank 15a
```

## Implications for solving

One 8-byte value per unrestricted live placement costs 148,228,671,769,203,464,152 bytes, before indexing or cube layers. Even one bit per placement and unordered roll needs 48,637,532,924,269,886,675 bytes after rounding up. Processing one billion **placements** per second without interruption takes about 587 years for one pass. Processing one billion **unordered roll cases** per second takes about 12,330 years per pass. These are dimensional estimates. They make no hardware throughput assumption about the measured implementations.

[Counts by checker limit](../benchmarks/counts.csv) include the separated domain. All separated races represent about 0.00757% of the static live unlocked placements, and two six-point homes about 0.0000000159%. The 64-bit reduction saves just over 1% of static placements. Its primary use is exact identification and routing, e.g. for out-of-core solving, without a collision table. These are bounds for explicit representations and enumeration. They give no lower bound on the description length of optimal play or the cost of a symbolic solver.
