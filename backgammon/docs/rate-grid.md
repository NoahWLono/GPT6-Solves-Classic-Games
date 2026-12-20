# Computing the match decay rate to a requested precision

The [rate formula](rate.md) uses a supremum of real prices. Here is a finite, fully rational alternative with a proved error bound. Its most expensive operation is solving one standard game with bounded stakes. The cost of that operation precludes a numerical full-board run here.

## Algorithm

For integer \(k\ge1\) put \(q=1+1/k\), \(N=2\cdot26^{30}\) and
\[
 h=1+\lfloor\log_2(k(6N+1))\rfloor .
\]
Build a single list of pairs
\[
  1\le i\le k,\qquad 0\le j\le k^2,\qquad J_h(q^i,q^{-j})\le1.
\]
Each [one-game test](moments.md) has rational terminal and pass prices. For \(n,m\in\mathbb N\), set
\[
   L=\max\left(\{0\}\cup\{i n-jm:(i,j)\text{ on the list}\}\right).
\]
Then
\[
   \boxed{\quad L/(k+1)\ \le S(n,m)\le\ (L+3n)/k.\quad}
\]
The endpoints differ by at most \(4n/k\), since \(L\le kn\). For an error of \(2^{-d}\) choose \(k=4n\,2^d+1\). For a rational ray divide by the common denominator using homogeneity. This estimates the **rate**, with no claim about relative error in a small match probability.

[Lean implementation](../DoubleSix/RateSolve.lean) `MatchRate.approximate size d n m` uses `size : Enumerate.Fifteen`, which must contain 15 and a proof of equality. This parameter keeps the board size from being evaluated as a closed constant during compilation. The returned pair is rational. `MatchRate.certified` proves inclusion and width. The verified algorithm only requires addition, multiplication, powers, integer and rational operations, finite game solution and list operations. All real numbers, exponentials and logarithms occur in the proof.

## Why the grid suffices

First \(q^k\ge 2\) by Bernoulli's inequality, \(q^{k^2}\ge 2^k\ge k+1\), and \(q^{2^h}\ge 2^{6N+1}\ge 2\cdot36^N\). Thus \(q^{-k^2}\le1-q^{-1}\), and a single [cutoff](moments.md#an-explicit-cutoff) tests all the grid prices.

For any successful pair \(A,L_0\) and \(0\le z\le1\), another pair with
\[
 1<B\le zA,\qquad 0<M\le1,\qquad M\le L_0\quad\text{or}\quad M\le1-z
\]
passes too. Indeed \(B^j\le zA^j+1-z,\ M^j\le zL_0^j+1-z\) for every positive \(j\). This common affine comparison survives the entire bounded game. [Lean proof](../DoubleSix/ExpRound.lean).

Write \(\delta=\log q\). For a successful price \(a=\log A,\ b=-\log L_0\), use the flat price if \(a\le 2\delta\). Otherwise take
\[
 i=\lfloor(a-\delta)/\delta\rfloor,\qquad
 j=\min(k^2,\lceil b/\delta\rceil).
\]
Then \(i\ge1,\ i\le k\) since \(A<2\), and the affine comparison at \(z=q^{-1}\) applies. The loss-coordinate cutoff is safe even when \(L_0\) is arbitrarily small. At \(x\ge y\) this reduces the line by at most \(2\delta x+\delta y\le 3\delta x\). For \(x\le y\) the true rate vanishes. Thus the finite support function underestimates \(S(x,y)\) by at most \(3\delta x\), simultaneously on the whole quadrant. Use \(1/(k+1)\le\log q\le1/k\) to obtain the rational enclosure.

## Verification and resources

* [Grid rounding](../DoubleSix/RateMesh.lean) and [explicit exponents](../DoubleSix/RateAccuracy.lean).
* [Single-game solver](../DoubleSix/RateOracle.lean) uses [permutation-reduced rational search](../DoubleSix/Compact.lean) and exact averaging over the 30 non-double opening outcomes.
* [Integer scan](../DoubleSix/RateInteger.lean), [final brackets](../DoubleSix/RateSolve.lean), [component log](../benchmarks/rate-grid.txt).

The unoptimized algorithm uses \(k(k^2+1)\) price tests. A fixed list then needs only integer products and comparisons at each queried score. In a practical implementation, for each \(i\) the successful \(j\)'s form a suffix by monotonicity of all loss prizes. Binary search finds its smallest member in \(O(\log(k+1))\) tests. Larger \(j\)'s for that \(i\) can be discarded. The current Lean implementation enumerates all pairs.

The personal exponent limit grows logarithmically in \(kN\). The point cap and the largest exponent in a prize power grow linearly in \(kN\). This is still enormous, even before accounting for the number of physical boards, checker optimization, cycles and the cost of exact rational search. The reference solver searches encodings of rational tables until it finds a fixed point. It is a proof of computability. The practical solver for small contact domains uses interval certificates instead.

Build with `LEAN_NUM_THREADS=1 lake build DoubleSix.RateSolve`. This checks correctness without launching the infeasible full-board calculation.
