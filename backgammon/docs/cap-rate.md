# A finite symmetric cap can give the exact tournament decay rate

Keep the ordinary 15-checker board, mandatory opening toss, Crawford rule and optimal play. At a fresh match opening write \(F_k(n,m)\) for the win probability with a common cube limit \(2^k\), with player 0 needing n points against m. In this section \(k\ge1\).

For \(a>0,b\ge0\) pay \(e^{aj}\) for winning j points and \(e^{-bj}\) for losing j points in a **single** game with the same cap and all ordinary offers enabled. Use optimal zero-sum play, with player 1 minimizing this positive prize. Let \(J_k^c(e^a,e^{-b})\) be the value before the opening throw. Append the origin to the set of pairs where \(J_k^c\le1\) and put
\[
       S_k(x,y)=\sup\{ax-by:(a,b)\text{ belongs to this set}\}.
\]

**Fixed-cap theorem.** For nonnegative integer scores with \(m_i>0\) eventually, \(n_i/i\to x\ge0\), \(m_i/i\to y\ge0\),
\[
      \frac{-\log F_k(n_i,m_i)}i\longrightarrow S_k(x,y).
\]
Both coordinate axes are included. [Lean proof](../DoubleSix/CapDecay.lean). The [ordinary tournament formula](rate.md) uses a different test with asymmetric rights. A cap sufficient for the actual score may grow with the score. Here the cap in the limit is constant.

## Finite scores

For each \(0<\epsilon\le1\), there is a finite \(K(k,\epsilon)\ge0\) such that for all n and all \(m>0\)
\[
 e^{-K(k,\epsilon)-S_k(n,m)-3\epsilon n}
 \le F_k(n,m) \le 2e^{-S_k(n,m)}.
\]

1. The [price edge](../DoubleSix/CapEdge.lean) is the same for every positive exponent. With t the root of the [post-Crawford polynomial envelope](series.md), every successful test satisfies \(1<A=e^a<t\). Conversely every such A works with \(L=e^{-b}=1-A/t\). A comparison with the one-game post-Crawford operator gives the strict upper endpoint. If \(A\ge t\), one can add a small strictly positive contribution to the otherwise zero loss awards without exceeding the new loss prizes, because \(L>0\) and the payouts are bounded. This would put the price strictly above one.
2. For the [upper bound](../DoubleSix/CapUpper.lean), first allow a finite multiplier C in place of 2. When both scores exceed the cap, the recursive offer rules allow direct induction on total score. Small n is trivial. For m at most the cap, compare to a sufficient cap and a successful unrestricted tournament test with the same A and possibly different L. The discrepancy in powers of L is bounded over this finite strip. Repeating the pair of scores d times and using [concatenation](concatenation.md) bounds \((F_k(n,m)A^nL^m/2)^d\) by C for every d. Thus 2 works for every pair.
3. The [lower bound](../DoubleSix/CapBarrier.lean) uses a quadratic penalty on the slopes of the support function as in the [ordinary rate proof](rate.md). In the interior put \(T=3\cdot2^k/\epsilon\). Every payout is at most \(T\epsilon\). Shifting the two active slopes by \(2\epsilon,\epsilon\) gives a test outside the family, so its price is at least one. The support inequalities bound every shorter match by the inductive continuation. Near the edges, positivity, the half-probability bound when ahead and the post-Crawford strip estimate supply the constant K.
4. [CapSurface](../DoubleSix/CapSurface.lean) uses the fair value of signed point awards and Bernoulli's inequality to prove \(A+L\le2\) for every successful test. Thus \(0\le a\le1\) and \(b\ge a\). The rate vanishes when \(x\le y\). Continuity up to the axes follows by the support comparison and approximation on fixed slopes. Divide the finite inequalities by i after taking logarithms and let \(\epsilon\) decrease to zero.

## Stabilization at positive rates

Write S for the ordinary tournament rate. [CapStabilize.uniform](../DoubleSix/CapStabilize.lean) proves that there is a constant \(C>0\) independent of scores and caps, such that for all \(h\ge1\) and \(x,y\ge0\)
\[
  |S_{h+1}(x,y)-S(x,y)|\le C2^{-h}x .
\]
If **either** rate is strictly above \(C2^{-h}x\), the two are exactly equal. Every positive tournament rate is consequently attained by every sufficiently large fixed cap. This is equality of exponents. It does not imply equality of finite-score probabilities or policies.

To see the mechanism, [compare](../DoubleSix/CapPartners.lean) the symmetric game to the two games in the [finite exponential price test](moments.md). For \(k>h\), its value lies between the price with extra minimizing offers and the price \(J_h\) limiting the minimizer at h and the maximizer at \(h+1\). Once \(A^{2^h}\) passes the established threshold, those bounds coincide. Choose \(C=2^r\) where the threshold holds at \(A=e\) and level r. Then it holds at \(A=e^{C/2^h}\) and h. All accepted slopes with \(a\ge C/2^h\) are identical for the two rates. The discarded slopes earn at most \(Cx/2^h\), which gives both conclusions.

```sh
lake build DoubleSix.CapStabilize
```

[Growing caps](growing-caps.md) strengthens the estimate to a single explicit additive error for all k, proves \(C=2^{66}\) sufficient and removes the fixed-k hypothesis from the comparison with ordinary play.
