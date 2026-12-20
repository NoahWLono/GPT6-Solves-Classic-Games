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

For integer \(q\ge0\), set \(B=q+1\) and
\[
 E_q(n)=6+48\cdot4^q(1+24B+B^2)+3n2^{-q}.
\]
[SoftFinite](../DoubleSix/SoftFinite.lean) proves both inequalities
\[
 \boxed{\quad S_k(n,m)-\log 2\ \le -\log F_k(n,m) \ \le S_k(n,m)+E_q(n).\quad}
\]
They also hold with both subscripts omitted. Further, for real \(x,y\ge0\) and \(k\ge2\), [SoftRates](../DoubleSix/SoftRates.lean) gives
\[
  |S_k(x,y)-S(x,y)|\le (\log 2)\,2^{1-k}x.
\]
For example, a 64 cube gives a rate error per unit x at most \((\log 2)/32\). There is no factor depending on the number of backgammon positions. Exact equality of rates has a different sufficient condition below.

Taking \(2^q\) within a factor two of \((n/(1+\log n)^2)^{1/3}\) as n tends to infinity gives \(O(n^{2/3}(1+\log n)^{2/3})\) uniform error in negative log probability. This asymptotic substitution is a paper corollary. One can also derive the limit by fixing q first, using continuity and homogeneity of S, then sending q to infinity.

These are absolute bounds on logarithms. At \(n=10^{12}\) the upper error divided by n is at most 0.010150148 using \(q=9\). At \(n=10^{32}\) it is below \(3.74\cdot10^{-9}\). Optimizing q at normal match lengths gives a vacuous bound. [Exact integer evaluation](../src/uniform_score.py) · [sample](../benchmarks/uniform-score.txt).

## Paying for the last offer

Let \(J_h(A,L)\) denote the [one-game test](moments.md) with the maximizer offering below exponent \(h+1\) and the minimizer below h. Write \(J_h^+(A,L)\) for the extension allowing the minimizer two further exponents. Recall
\[
           J_h^+(A,L)\le J_k^c(A,L)\le J_h(A,L)
           \qquad(k>h).
\]
The left price is also at most every \(J_j\) for \(j\ge h\), while \(J_j\) is decreasing in j. This sandwiches the ordinary tournament test as well.

**Offer comparison.** Suppose \(h>0,\ A\ge1,\ 0\le M\le L\le1\), and for every integer \(s\ge 2^h\)
\[
              A^s\ge 2,\qquad 2 M^s\le L^s.
\]
Then \(J_h(A,M)\le J_h^+(A,L)\).

Use the table for the smaller loss base M as a Bellman subsolution in the extended game. For an added offer at stake s, the minimizer owns. In the old game neither side can double at this right. Call the old rolling price x and the old rolling price with the cube turned and taken y. At the latter right the maximizer can always decline to offer. On every terminal win or loss with factor f,
\[
         2 A^{sf}\le A^{2sf},\qquad
         2 M^{sf}\le M^{2sf}+L^s.
\]
Thus \(2x\le y+L^s\), by affine comparison, hence \(x\le\max(y,L^s)\). This maximum is a lower bound on the extended offer with the old continuation, even if some chance of winning is arbitrarily small. All shared moves have weakly larger prices. Apply bounded-game comparison and the opening average. [Roll calculation](../DoubleSix/SoftOffer.lean) · [Bellman argument](../DoubleSix/SoftExtend.lean).

In slope coordinates take \(A=e^a,\ L=e^{-b},\ M=e^{-(b+\eta)}\). For \(\eta>0,\ 2^h\eta\ge\log 2,\ a\ge\eta\), every pair accepted by **either** test family becomes a pair accepted by both when changing b to \(b+\eta\). This costs \(\eta y\) in the objective. Pairs with \(a<\eta\) contribute at most \(\eta x\). For \(x\ge y\) this proves the rate bound, with \(\eta=(\log2)2^{1-k}\). For \(x\le y\) both rates vanish.

## A uniform induction

1. Set \(\epsilon=2^{-q},\ \theta=\epsilon/2,\ h=q+1\). Use a maximum comparison payout \(D=3\cdot2^{h+2}\), and a smoothing penalty \(T=D/\theta=48\cdot4^q\). For \(k\le h\) actual payouts already fit. For \(k>h\), [UniformTrack](../DoubleSix/UniformTrack.lean) transfers the extended game comparison to the actual score recursion even when \(2^k<n\). Along with interior score conditions it only needs \(2^{h+1}\le n\).
2. Use a [near-maximizer](../DoubleSix/SurfaceSmooth.lean) of the quadratically penalized support function within \(\theta/2\). Near-optimality at the looser tolerance \(\epsilon/2\) puts \((a+2\epsilon,b+\epsilon)\) outside the accepted family. Thus \(J_h\) at those slopes is at least one. Apply the offer comparison with \(\eta=\theta\) to obtain \(J_h^+\ge1\) at \((a+2\epsilon,b+\theta)\). The smaller shift in the loss coordinate is paid for by the tighter tolerance and the payout bound \(D=T\theta\). This is the [interior step](../DoubleSix/UniformStep.lean).
3. Near the short score edge a single supporting pair works at every k. At the [strip root](series.md) t take \(a=\log t-\epsilon\), \(b=-\log(1-e^{-\epsilon})\), or the origin if \(a\le0\). Thus \(\log t\le a+\epsilon\) and \(b\le\log 2-\log\epsilon\le B\). [Edge proof](../DoubleSix/UniformEdge.lean).
4. The initial error \(6+T(1+24B+B^2)\) covers all \(m\le24T\), and also \(n\le m\) by score symmetry and monotonicity. [Induction](../DoubleSix/UniformBound.lean) gives the remaining \(3\epsilon n\) in the interior. At a fixed score the match probability agrees exactly with ordinary play at all sufficiently large caps. Take the rate limit there to get the same inequality for the ordinary game. The lower cost bound is the exponential ceiling for [fixed caps](../DoubleSix/CapSurface.lean) and [ordinary play](../DoubleSix/MatchRate.lean).

## A sufficient threshold for exact equality

For \(C=2^{66}\), \(x,y\ge0\), \(k\ge2\), [UniformNumbers](../DoubleSix/UniformNumbers.lean) gives
\[
  \max\{C2^{1-k}x,S_k(x,y)\}=\max\{C2^{1-k}x,S(x,y)\}.
\]
The two rates agree **exactly** if either exceeds this larger threshold.

1. In the cubeless win-only game freeze the names of the two players. Interchanging names complements the probability, and permuting checker lists leaves it unchanged. Consequently two probabilities strictly below half on the same physical roller-frame board must agree, even if names differ. [ChanceMirror](../DoubleSix/ChanceMirror.lean) uses comparison under an additive offset and player exchange to prove this without assuming any symmetry of a chosen optimizer.
2. There are \(N=18\,528\,583\,971\,150\,433\,019\) [static ranks](complexity.md). For a positive probability p, suppose \(36^{N+1}p<1\). The values \(p,36p,\dots,36^Np\) all lie below half. Each successive half-open interval \((36^ip,36^{i+1}p]\) must contain an actual value by the [no-gap argument](../DoubleSix/ExpChance.lean). These witnesses together with p give \(N+1\) distinct ranks, impossible. Thus \(p\ge36^{-(N+1)}\). The bound includes positions reached after decisions. It needs no reachability assumption about the opening.
3. The elementary estimates \(2\le e,\ 36\le(1+15/256)^{64}\le e^{15/4}\) give \(2\cdot36^{N+1}\le e^C\). This is enough for the [asymmetric exponential test](moments.md) at gain slope \(C/2^h\), \(h>0\). [ChanceBound](../DoubleSix/ChanceBound.lean) establishes the numerical constant. The resulting [cap comparison](cap-rate.md#stabilization-at-positive-rates) gives the identity of the two clipped rates.
```sh
LEAN_NUM_THREADS=1 lake build DoubleSix.SoftFinite
PYTHONPATH=src python3 -m unittest discover -s tests -p test_uniform_score.py
python3 src/uniform_score.py 100000000000000000000000000000000
```
