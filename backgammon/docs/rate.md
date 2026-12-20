# An exact exponential rate for standard tournament matches

At a fresh pre-Crawford opening, let \(F(n,m)\) be the probability that player zero wins the match under optimal play, with \(n,m\) points respectively to go. The cap is sufficient for the score. Set \(F(0,m)=1\) for \(m>0\).

For every pair \(a>0,\ b\ge0\), test the following one-game prize schedule with the ordinary fifteen checkers and mandatory opening roll. Pay \(e^{aj}\) on winning \(j\) points, and \(e^{-bj}\) on losing \(j\) points. The second player minimizes that positive prize. Use the [finite exponential test](moments.md), with no Jacoby rule. Write \(E\) for all pairs that pass, together with \((0,0)\), and put
\[
  S(x,y)=\sup_{(a,b)\in E}\{a x-b y\},\qquad x,y\ge0.
\]

**Theorem.** For any two sequences of nonnegative integer scores \(n_i,m_i\), with \(m_i>0\) eventually, suppose \(n_i/i\to x\) and \(m_i/i\to y\) are finite. Then
\[
   \lim_{i\to\infty}\frac{-\log F(n_i,m_i)}{i}=S(x,y).
\]
In particular \(n_m/m\to x\) gives rate \(S(x,1)\). The theorem allows arbitrary rounding of scores and both coordinate axes. It concerns the exponential order. At a zero rate it does not distinguish a constant probability from slow decay.

The function \(S\) is continuous, convex and positively homogeneous. It vanishes exactly for \(x\le\rho y\), for the [rational critical ratio](frontier.md) of the **standard game**. Its increase per unit of \(x\) is at most \(\log t\), where \(t\) is the [post-Crawford root](series.md). In fact \(S(x,0)=x\log t\). The formula reduces the rate to security prices in single games. Full-board prices and numerical values of \(\rho,t\) have not been computed.

The [algebraicity theorem](algebraic-rate.md) gives a maximizing pair of prices at positive rates with both scores growing. The exponential of the rate at any nonnegative integer direction is algebraic.

The [finite grid algorithm](rate-grid.md) approximates this rate with rational endpoints of any requested precision. Its Lean implementation is proved correct. For actual numerical intervals see the [standard match rate bounds](rate-numbers.md).

## Finite-score comparison

For \(0<\epsilon\le1\) there is a nonnegative \(K\) independent of both scores such that
\[
 e^{-K-S(n,m)-3\epsilon n}\ \le\ F(n,m)\ \le\ 2 e^{-S(n,m)}
 \quad(n\ge0,\ m\ge1).
\]
The right side follows by taking the supremum of the [one-game bounds](moments.md). We prove the other direction.

Choose \(h\) satisfying the [large-cube condition](moments.md#an-explicit-cutoff) at \(A_0=e^{2\epsilon}\). Put \(D=3\cdot 2^{h+2}\) and \(T=D/\epsilon\). Enlarge the price set to
\[
  C=\{(a,b):0\le a\le1,\ b\ge0,\quad a x-b y\le S(x,y)\text{ for all }x,y\ge0\}.
\]
Every successful test has \(a<\log t\le\log 2<1\), so \(C\) contains \(E\). The set \(C\) is closed under midpoints. Define
\[
 B(a,b;x,y)=a x-b y-T(a^2+b^2),\qquad \Phi(x,y)=\sup_{(a,b)\in C}B(a,b;x,y).
\]
Thus \(0\le\Phi\le S\) on the quadrant. There is no requirement that a price in \(C\) pass the game test.

**Local estimate.** Choose \((a,b)\in C\) with \(B(a,b;x,y)\ge\max(0,\Phi(x,y)-\epsilon/2)\). For every \((c,d)\in C\), evaluating the midpoint gives
\[
 B(c,d;x,y)\le\Phi(x,y)+\epsilon/2-\tfrac T2((c-a)^2+(d-b)^2).
\]
For \(1\le j\le D\) we have \(v j\le T v^2/2+\epsilon j/2\) by completing a square. Apply this with \(v=a-c\) and \(v=d-b\) and take suprema. This yields both estimates
\[
 \Phi(x-j,y)\le\Phi(x,y)-aj+\epsilon j,\qquad
 \Phi(x,y-j)\le\Phi(x,y)+bj+\epsilon j.
\]
No differentiability is needed at ties.

When \(x\ge y\ge24T,\ y\ge1\), the shifted price \((a+2\epsilon,b+\epsilon)\) **fails** the test. Otherwise its penalized bid would be at most \(\Phi\). Its increase above the chosen bid is
\[
 \epsilon(2x-y-T(4a+2b+5\epsilon))>\epsilon/2
\]
since \(24T\le x,\ a\le1\) and \(24Tb\le yb\le x\) by the nonnegative bid. This is a contradiction.

**Boundary.** Take \((a_0,b_0)\in E\) with \(a_0+\epsilon\ge\log t\). Use the flat price if \(\log t\le\epsilon\), and otherwise take \(a_0=\log t-\epsilon\), \(b_0=-\log(1-e^{-\epsilon})\). The latter passes already at \(h=0\). A sufficient reserve is
\[
 K=\log 2+5\log t+24T b_0+T(a_0^2+b_0^2).
\]
Define \(P(n,m)=\exp(-K-\Phi(n,m)-3\epsilon n)\). At \(n\le m\) we have \(P\le1/2\le F\). For \(1\le m\le24T\), evaluate \(\Phi\) at \((a_0,b_0)\). The reserve gives \(P\le 1/(2t^{n+5})\le F\) by the post-Crawford comparison.

**Interior.** Induct on \(n+m\) with \(n>m>24T\). Take the shifted bases \(A=e^{a+2\epsilon}\ge A_0,\ L=e^{-b-\epsilon}\). The local estimates and induction give, for every \(1\le j\le D\),
\[
 P(n,m) A^j\le P(n-j,m)\le F(n-j,m),\qquad
 P(n,m) L^j\le P(n,m-j)\le F(n,m-j).
\]
Failure of the test gives \(J_h(A,L)>1\). By the [finite-game lower comparison](moments.md), \(F(n,m)\ge P(n,m) J_h(A,L)\ge P(n,m)\). This closes the induction. Replacing \(\Phi\) by \(S\) weakens the lower bound as required.

## Limit and zero set

The supremum of linear prices gives homogeneity and convexity. For continuity along a path to \((x,y)\) any single price gives the required lower limit. For the upper limit, whenever \(z\le x+\delta,\ w\ge(1-\delta)y\), \(0<\delta<1\), we have \(S(z,w)\le S(x,y)+\delta(x+1)\). This works even as \(y\to0\), where the possible loss coordinates are unbounded. Divide the finite-score comparison in logs by \(i\), take limits at fixed \(\epsilon\), then let \(\epsilon\) decrease to zero.

The necessary test inequality \(\rho(e^a-1)\le1-e^{-b}\) implies \(\rho a\le b\). In the converse direction take \(U/V>\rho\) with \(Uy<Vx\). A slightly smaller ratio still exceeds \(\rho\), so it fails a finite linear price test. A sufficiently small perturbation \(q>1\) turns that test into a successful exponential price \(A=q^V,\ L=q^{-U}\). Indeed on the finitely many reachable awards the two power sequences are bounded above by the same positive affine transform of the tilted rewards, with intercept one. Thus \(S(x,y)\ge(Vx-Uy)\log q>0\).

## Proof map and reproduction

* [All supporting prices](../DoubleSix/Surface.lean), [midpoints and steps](../DoubleSix/SurfaceSmooth.lean), [failed shifted test](../DoubleSix/SurfaceStep.lean).
* [Standard upper bound and edge](../DoubleSix/MatchRate.lean), [boundary and local prices](../DoubleSix/RateBarrier.lean), [score induction and two-sided inequality](../DoubleSix/RateLower.lean).
* [Exponential test at any supercritical rational slope](../DoubleSix/ExpRay.lean), [zero set, convexity and axes](../DoubleSix/RateShape.lean).
* [Continuity within the quadrant](../DoubleSix/RateContinuous.lean) and [sequence theorem](../DoubleSix/RateLimit.lean).

Run `LEAN_NUM_THREADS=1 lake build DoubleSix.RateLimit`. See the [component log](../benchmarks/rate.txt) and [integrated log](../benchmarks/lean.txt). The proof uses Mathlib's real exponential and logarithm. No numerical approximation, sampling claim or evaluation of all board states enters the theorem.
