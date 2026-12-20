# One finite-score bound for every cube ceiling

Use the usual fifteen-checker match opening and Crawford rule. The first player needs \(n\ge0\) and the second \(m>0\). Let \(F_k(n,m)\) be the optimal probability of a first-player win with a fixed maximum cube \(2^k\), \(k\ge1\). Use \(F,S\) for [ordinary play and its decay rate](rate.md) and \(S_k\) for the [fixed-cap rate](cap-rate.md). All logarithms are natural.

## A varying cap

Take **any** sequence of ceiling exponents \(k_i\to\infty\), with one ceiling for the entire match at index i. Suppose \(n_i/i\to x\), \(m_i/i\to y\) and \(m_i>0\) eventually. Then
\[
                 \lim_{i\to\infty} -\frac{\log F_{k_i}(n_i,m_i)}{i}=S(x,y).
\]
This includes the axes. No monotonicity or minimum growth rate for the ceilings is needed. More generally, even for oscillating positive exponents, the scaled cost follows the scaled fixed-cap rate whenever the latter has a limit. [Lean proof](../DoubleSix/UniformLimit.lean).

The issue is uniformity. A separate equivalent for each k allows its error constant to grow arbitrarily quickly with k. We bound that constant independently of k.

## Explicit error

For integer \(q\ge0\), set \(C=2^{66}\), \(B=q+1\), and
\[
 E_q(n)=6+6C\cdot4^q(1+24B+B^2)+3n2^{-q}.
\]
[UniformNumbers](../DoubleSix/UniformNumbers.lean) proves both inequalities
\[
 \boxed{\quad S_k(n,m)-\log 2\ \le -\log F_k(n,m) \ \le S_k(n,m)+E_q(n).\quad}
\]
They also hold with both subscripts omitted. Further, for real \(x,y\ge0\) and \(k\ge2\),
\[
  \max\{C2^{1-k}x,S_k(x,y)\}=\max\{C2^{1-k}x,S(x,y)\}.
\]
Thus the rates agree exactly when either exceeds the threshold. Otherwise the difference is at most \(C2^{1-k}x\). Both rates lie between zero and x, giving the additional trivial bound x.

To see the order of the error as \(n\to\infty\), take \(2^q\) within a factor two of \((n/(1+\log n)^2)^{1/3}\). This gives a uniform \(O(n^{2/3}(1+\log n)^{2/3})\) additive error in negative log probability. The displayed finite inequalities are checked in Lean. The asymptotic substitution is a paper corollary. One can also derive the limit by fixing q first, using continuity and homogeneity of S, then sending q to infinity.

These are absolute bounds on logarithms. They are far too conservative for estimating ordinary tournament probabilities. For instance, at \(n=10^{32}\) the upper error divided by n is at most 0.004721606 using \(q=10\). Optimizing q at normal match lengths gives a vacuous bound. [Exact integer evaluation](../src/uniform_score.py) · [sample](../benchmarks/uniform-score.txt).

## Proof and the size of the cutoff

1. In the cubeless win-only game freeze the names of the two players. Interchanging names complements the probability, and permuting checker lists leaves it unchanged. Consequently two probabilities strictly below half on the same physical roller-frame board must agree, even if names differ. [ChanceMirror](../DoubleSix/ChanceMirror.lean) uses comparison under an additive offset and player exchange to prove this without assuming any symmetry of a chosen optimizer.
2. There are \(N=18\,528\,583\,971\,150\,433\,019\) [static ranks](complexity.md). For a positive probability p, suppose \(36^{N+1}p<1\). The values \(p,36p,\dots,36^Np\) all lie below half. Each successive half-open interval \((36^ip,36^{i+1}p]\) must contain an actual value by the [no-gap argument](../DoubleSix/ExpChance.lean). These witnesses together with p give \(N+1\) distinct ranks, impossible. Thus \(p\ge36^{-(N+1)}\). The bound includes positions reached after decisions. It needs no reachability assumption about the opening.
3. The elementary estimates \(2\le e,\ 36\le(1+15/256)^{64}\le e^{15/4}\) give \(2\cdot36^{N+1}\le e^C\). This is enough for the [asymmetric exponential test](moments.md) at gain slope \(C/2^h\), \(h>0\). [ChanceBound](../DoubleSix/ChanceBound.lean) establishes the numerical constant. The resulting [cap comparison](cap-rate.md#stabilization-at-positive-rates) gives the identity of the two clipped rates.
4. Fix \(0<\epsilon\le1\). Choose a test height h sufficient at gain \(e^{2\epsilon}\). The [interior step](../DoubleSix/UniformStep.lean) in the smoothed support argument uses a maximum payout \(D=3\cdot2^{h+2}\), independent of k. For \(k\le h\) actual payouts already fit. For \(k>h\) the single-game exponential comparison stabilizes at h for the shifted supporting slope. [UniformTrack](../DoubleSix/UniformTrack.lean) transfers this comparison to the actual score recursion even when \(2^k<n\). The argument only needs \(2^{h+1}\le n\), along with the interior score conditions. Take a smoothing parameter \(T\ge D/\epsilon\).
5. Near the short score edge a single supporting pair works at every k. At the [strip root](series.md) t take \(a=\log t-\epsilon\), \(b=-\log(1-e^{-\epsilon})\), or the origin if \(a\le0\). Thus \(\log t\le a+\epsilon\) and \(b\le\log 2-\log\epsilon\). The same pair works in the ordinary tournament test by stabilization when \(a>0\). [Edge proof](../DoubleSix/UniformEdge.lean).
6. For any \(B\ge\log 2-\log\epsilon\), the initial error \(6+T(1+24B+B^2)\) covers all \(m\le24T\), and also \(n\le m\) by score symmetry and monotonicity. [Induction](../DoubleSix/UniformBound.lean) gives the remaining term \(3\epsilon n\) in the interior. Set \(\epsilon=2^{-q}\), \(h=65+q\), \(T=6C4^q\), \(B=q+1\). The lower cost bound is the finite-score exponential ceiling already proved for [fixed caps](../DoubleSix/CapSurface.lean) and the [ordinary match](../DoubleSix/MatchRate.lean).

```sh
LEAN_NUM_THREADS=1 lake build DoubleSix.UniformNumbers
PYTHONPATH=src python3 -m unittest discover -s tests -p test_uniform_score.py
python3 src/uniform_score.py 100000000000000000000000000000000
```
