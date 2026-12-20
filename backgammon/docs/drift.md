# A contraction and stake bound from one perturbed checker calculation

The two owned rights of an unlimited doubling cube have a useful property. One extra calculation of **ordinary checker prices** can bound every optimal and nearly optimal decision, including deviations on observed rolls. It can also turn a numerical residual into a distance to the unique solution. This makes it possible to check trial weights without building the graph of competitive moves.

## Notation and numerical tests

Use [alternating directed sweeps](rights.md) to produce a box \(L\le v\le U\), in roller signs. A is the right without an offer, B the right with an offer, and \(D(a)=\min(1,2a)\). Write \(R\) for the ordinary roll, maximizing the negative child price separately at each roll and then averaging. The successor has the opposite right. Finish payments are fixed. With \(T_A=R_A\), the other update is
\[
                     T_B=\max(R_B,D(T_A)).
\]
The subscript on \(R\) names the **current** right. All variables can depend on board, owner and the identity of the roller. No symmetry of an unknown solution is assumed. In this notation \(T\) is order reversing. The Lean files use fixed player signs internally and convert to roller signs in inequalities.

Require \(L\le T(U)\), \(T(L)\le U\). Choose a width \(w\ge\max(U-L)\), a decision margin \(e\ge2w\) and \(K>0\) with \(Kw\le1\). For proposed weights \(1\le h\le M\), use
\[
                       P_i=L_i-h_i/K .
\]
Leave terminal prices unchanged. Test the following inequalities at every board.
\[
\begin{aligned}
 K(R_A(P)-L_A+e)       &\le h_A-1,\\
 K(R_B(P)-L_B+2e+w)    &\le h_B-1,\\
 2(h_A-1) &\le h_B-1
  \quad\text{if }2L_A\le1+e\text{ and }2(L_A+w)+e\ge L_B .
\end{aligned}
\]
A still lower probe is also valid. The independent verifier uses the displayed \(P\) exactly, without rounding a dice average. We use \(K=8192,\ w=256/S,\ e=512/S\), with \(S=2^{27}\) for reduced original games and \(2^{28}\) when both have borne off. These numbers leave room for the extra error when the stake doubles before a fallback.

## Why this gives contraction

For \(x,y\) in the box set \(d=\max_i |x_i-y_i|/h_i\). Then \(0\le t=Kd\le1\). Each successor satisfies
\[
                   y_i\ge(1-t)x_i+tP_i .
\]
Every payoff to the roller from the same legal checker move is therefore at most the corresponding interpolation of its two prices. At terminal moves interpolation is exact. Taking maxima and expectations gives
\(R(y)\le(1-t)R(x)+tR(P)\).
The first two tests and \(R(x)\le T(x)\), \(L\le T(x)\) give, in either right,
\[
                  R_i(y)\le T_i(x)+(h_i-1)d.
\]
On a take the factor is at most \(2(h_A-1)\). If the gate in the last test fails, either the pass value is already available at \(x\) or the take at \(y\) pays at most \(L_B\). Swapping \(x,y\) proves
\[
                |T_i(x)-T_i(y)|\le(h_i-1)d .
\]
The argument allows different optimal moves and cube actions at the two endpoints. It applies to the whole box.

The [Lean comparison of legal checker moves](../DoubleSix/DriftRoll.lean) and [cube proof](../DoubleSix/DriftCube.lean) give this estimate in the standard game on both owned rights whenever each player has at least a specified number off. [DriftError](../DoubleSix/DriftError.lean) gives three consequences.

* Any two fixed points in the box coincide on all included rows.
* If the residuals of \(x,y\) differ by at most \(\epsilon\) at each included row, then \(|x_i-y_i|\le h_i\epsilon\). In particular, a test vector with residual at most \(\epsilon\) is this close to the solution. The proof takes a coordinate attaining \(d\) and cancels the common \((h_i-1)d\).
* Iteration from anywhere in the box has error at most \(h_i(1-1/M)^n/K\) after \(n\) steps.

[Drift.certified](../DoubleSix/DriftGlobal.lean) combines these statements with fixed-point existence, the alternating calculation from trivial bounds and the stationary check. Thus **every** global normalized solution agrees on the included rows. It is essential to enclose all fixed points before using a local contraction to infer this conclusion. The Lean theorem quantifies over directed updates and numerical inequalities. Reading the concrete files and checking them are native computations. With fewer original checkers the same proof applies by changing the population in the rules.

## Why it bounds stake growth

For an observed checker roll, keep a child if its lower price is at most the least upper price plus \(e\). Negating a terminal award gives its child price. Call the best payoff with upper children \(b\) and the best with perturbed children \(p\). For a retained child of weight \(h'\), \(p\ge b-e+h'/K\). This also bounds the zero charge assigned to discarded histories since a best upper-price choice is retained. On averaging over the 36 rolls the worst charge is bounded by
\[
                       K(R_i(P)-R_i(U)+e).
\]
For A, \(L_A\le R_A(U)\). At B keep voluntary rolls if \(L_B\le R_B(U)+w+e\). The first two tests now give expected charge at most \(h_i-1\). Keep offers if \(L_B\le2(L_A+w)+e\), and takes if \(2L_A\le1+e\). On a retained accepted offer use the third test and the A checker calculation, multiplying by the new stake. A pass has zero charge.

Failure of any one test loses strictly more than \(e\) for the decision maker with true continuation. For a voluntary roll use \(R_B(v)\le R_B(U)+w\). For a failed offer the best possible value against optimal response is at most \(2(L_A+w)\), and for a failed take compare with passing. [DriftKeep](../DoubleSix/DriftKeep.lean) and [DriftSafe](../DoubleSix/DriftSafe.lean) prove the charge and departure inequalities, including the comparison with actual legal plays, and derive the contraction tests from the stronger numerical tests.

Use the [safe-strategy argument](safe-money.md) with these tests. The fallback uses the finite directed trajectory. If the last sweep is an even H, the roller's lower guarantee uses H turns and the other player's upper guarantee uses H−1. At zero turns never offer and pass every offer. A switch costs at most \(2w\) initial stakes. [Guard.security](../DoubleSix/Guard.lean) formalizes the aggregate summability and gain argument. Turning all conditional one-decision inequalities into history probabilities remains a paper argument. This test alone does not identify exact maximizers, solve centered play or make every unrestricted strategy pair integrable.

## Implementation

The [producer](../src/factor_drift.cpp) starts weights at zero. Compute the A test requirement with the old B weights and round upwards, using a minimum weight of one. Compute B with the old A weights for a roll and the new A weights for the take term. Store \(P\) in place of the weights. Use a 32-bit grid at \(Q=2^{26}\), with bias \(4Q+1\), lowering each L to the nearest grid point below it and rounding roll expectations up. Each unit of h changes the word by \(Q/K=8192\). Reject a proposed weight above K. The entire working range, including the largest possible pre-rounding sum, fits the [ordinary pricing kernel](../src/factor_ops.hpp). The procedure is monotone in the weights. Equality of two integer totals stops the search. No result depends on this stopping heuristic since the emitted weights undergo an independent check.

The [checker](../src/check_drift.cpp) uses count vectors, independent ranks, both orders of two-step prefixes and a cached second pair of moves for doubles. It computes simultaneous minima of the two **exact** perturbed prices, without reference to the solver's averaging or layout. Two priority bits separate number of moves and higher die. It shifts each unsigned lower word by \(2^{26}-(S/K)h\), keeping all prices strictly between 0 and \(2^{30}\) for checked weights from 1 through 1024. All summations and slack comparisons are signed 64-bit. The first two reported excesses use \(36S/K\) units per weight, the last whole weights. Zero excess is permitted because every test already subtracts one unit of weight.

The DSH1 file holds eight unsigned 64-bit little-endian words giving 0x31485344, population, late flag, even cutoff, S, side count, live count and peak weight. Then come A and B in [DSR1 order](rights.md) with one unsigned 16-bit weight per live row per right. On four checkers the file would take 1.357 GB. Projected principal allocations are 11.57 GB for search and 10.51 GB for the independent weight replay with four threads. Check the stationary price inequalities separately. Their native replay has a larger peak.

## Experiments

Run `make test-drift` for the [small tests](../benchmarks/drift-test.txt). Negative cases include an all-ones array with a matching peak. For three original checkers, use the following commands from this directory.

```sh
make build/factor_rights build/check_rights build/factor_drift build/check_drift
export OMP_NUM_THREADS=1 OMP_WAIT_POLICY=PASSIVE
build/factor_rights 3 build/dr3 186 pair
build/check_rights 3 build/dr3
zstd -dc certs/drift/live3.h.zst >build/dr3.h
build/check_drift 3 build/dr3 build/dr3.h
build/factor_drift 3 build/dr3.last build/again.h 250
cmp build/dr3.h build/again.h
lake build DoubleSix.DriftSafe
```

[Hypergammon](../benchmarks/drift-live3.txt) needed 121 weight updates. The peak was 79, so the certified contraction factor in the weighted maximum norm is at most \(78/79\). All 7,953,353 boards passed. The largest stationary width was \(56/2^{27}\). The weight verifier considered 1,391,541,950 two-step prefixes and 593,455 potential offer-take pairs in 5.38 CPU seconds. Generating the box took 109.7 CPU seconds, its independent last-step and stationary check took 32.0, and searching for weights took 82.5. Reproducing the directed trajectory uses the stated native producer. The independent price checker does not replay every intermediate update. The previous [full exact policy certificate](safe-money.md) remains independently available.

[Last three of fifteen](../benchmarks/drift-late3.txt) gave peak 69 after 131 weight updates, contraction factor at most \(68/69\), largest stationary width \(46/2^{28}\) and 625,523 potential offer-take pairs. To reproduce, add `late` to each of the four native commands, use the same cutoff 186 and substitute [late3.h.zst](../certs/drift/late3.h.zst) for the weights. Both raw weight digests appear at the end of the corresponding log. The archives here are supplementary certificates for the owned equations, independent of the earlier exact policy archives.

## Four original checkers

The same test now covers all **339,136,154** live contact and non-contact boards of the four-original-checker game, allowing every possible prior bear-off count. Scoring includes gammons and backgammons. This is the two owned rights of a live cube. All computations use a unit starting stake. A physical stake multiplies these numbers.

| Computation | Result | Wall seconds | Peak RSS in KiB |
|---|---|---:|---:|
| [Directed price calculation](../benchmarks/rights4.txt) | 210 sweeps | 4,716.7 | 8,658,936 |
| [Independent price replay](../benchmarks/check-rights4.txt) | 678,272,308 prices, zero update, order or barrier failures | 633.7 | 14,381,500 |
| [Weight search](../benchmarks/rights4-drift.txt) | 164 sweeps, A peak 92, B peak 101 | 4,208.5 | 11,308,516 |
| [Independent weight replay](../benchmarks/check-drift4.txt) | 90,564,708,531 prefixes, 23,616,546 possible double and take branches, zero errors | 108.9 | 10,272,016 |

The largest widths are \(56/2^{27}\) and \(62/2^{27}\), both below the required \(256/2^{27}\). The minimum excesses for rolling are 3 and 2 in the checker's integer units. The minimum excess for an accepted double is zero. Thus **the weighted contraction factor is at most \(100/101\)** inside the checked box. Together with the finite directed trajectory this isolates the same two owned prices for every normalized solution. It supplies the stake bound needed to play exact maximizers safely with a fallback. Identifying those maximizers requires a separate calculation.

There is also a simple pair of finite strategies at this precision. At a pre-roll root, play the maximizers underlying the lower end of the 210-step calculation for the roller and the minimizers underlying the 209-step upper end for the other side. Each player follows their own countdown in complete checker turns. At expiration decline to offer and pass all offers. Against arbitrary opposition this bounds the additional stake by a finite power of two. At expiration the guarantee is the trivial three-stake bound. Rolling gives the dice average of the individual one-turn guarantees. Doubling takes the smaller of the pass and doubled guarantees, using the A checker action on a take. Backward induction, with outward rounding and swapped signs at each turn, gives the two endpoints. Their gap bounds loss from optimal play by \(62/2^{27}<4.62\cdot10^{-7}\) per unit stake. These finite strategies can be obtained by recomputation of the relevant endpoint at each step. They do not require a tie-breaking theorem.

At this precision the checker sees 14,014,035 and 14,436,355 ordered-roll overlaps. It does certify a response on all but 40 boards and an offer or roll on all but 115. These counts refer to allowed comparisons, including exact equalities. They do not count mistakes.

### Reproduce

Budget at least 16 GiB RAM, using a single large verifier at a time, and 7 GB disk for the three final working files, with extra temporary space for checkpoint replacements. The price and weight outputs occupy 6,782,723,272 bytes together. The linked logs record raw SHA-256 digests. Reconstruct in an empty working directory under `build`, keeping the exact filenames below for direct digest comparison. NumPy is used by the optional width check only.

```sh
make build/factor_rights build/check_rights build/factor_drift build/check_drift
export OMP_NUM_THREADS=4 OMP_WAIT_POLICY=PASSIVE
build/factor_rights 4 build/ro4 210 pair every=50
python3 scripts/right_width.py build/ro4 --limit 256
build/check_rights 4 build/ro4
build/factor_drift 4 build/ro4.last build/ro4.h 256
build/check_drift 4 build/ro4 build/ro4.h
grep -hE '^[0-9a-f]{64}  build/ro4\.' benchmarks/rights4{,-drift}.txt | sha256sum -c -
```

The independent price checker verifies the last update and both stationary inequalities. Earlier directed steps use deterministic regeneration by the producer. The arrays are native computation with digests and reproduction commands. No direct Lean evaluation of the four-checker data is claimed.
