# The score dependence of standard post-Crawford play

## Result

Let \(P_n\) be the probability that a trailer needing \(n\) points wins the match against a leader needing one point. Begin at the standard fifteen-checker opening, after Crawford, with both players using optimal strategies. Put \(P_0=1\). Assume the first double is available. Let \(t\) be the [unique opening price parameter](series.md#standard-fifteen-checker-theorems), an algebraic number of degree at most six with \(2^{1/6}\le t\le2\).

**Theorem.** There are \(d\in\{1,2,3,4,6\}\) and \(d\)-periodic constants \(c_i\) in \([t^{-5},1]\) such that for every \(i\ge0\)
\[
 \lim_{k\to\infty} t^{dk+i} P_{dk+i} = c_i .
\]
In particular the least period belongs to this same list and
\[
 \lim_{n\to\infty}\frac{P_{n+12}}{P_n}=t^{-12}.
\]
These statements hold simultaneously for every positive exponent cap. They are [proved in Lean](../DoubleSix/PostLimit.lean), including the finite test used below. The general theorem needs only the [six-price opening law](../DoubleSix/Series.lean) and independence from its fifth input. There is no assumption that a single checker policy eventually works, that any particular exit has positive probability or that the polynomial is irreducible.

The result constrains score dependence without evaluating the full opening. The actual period and numerical constants for the standard opening are unknown here. At a strict limiting comparison, an optimal decision eventually settles on that phase. A limiting tie can be harder. The [earlier stability test](stability.md) gives stronger policy conclusions under extra hypotheses. The [one-checker solution](series.md) verifies an actual stationary policy by a finite exact computation.

## Normalization and limit points

Write \(x_n=t^nP_n\) and \(G(v)=H((t^jv_j)_j)\), where \(H\) is the opening value given the trailer's winning awards. A trailer loss pays zero. For \(n\ge6\), \(x_n=G((x_{n-j})_j)\). On the six coordinates of \(X=(x_{n-1},\ldots,x_{n-6})\), indexed 0 through 5, the map \(F\) inserts the new value at 0 and shifts the first five entries one step right. The new value ignores coordinate 4 since a trailer cannot win five points. This uses the scoring of singles, gammons, backgammons and passes with at most one accepted double.

The [normalized recurrence](../DoubleSix/Phases.lean) is order-preserving and positively homogeneous. It fixes every positive constant vector, so it preserves the compact box \([t^{-5},1]^6\) containing the first window. For positive vectors define the directed ratio
\[
 r(x,y)=\max_{0\le i<6} x_i/y_i.
\]
Then \(r(Fx,Fy)\le r(x,y)\) by comparison with \(r(x,y)y\), and \(r(x,z)\le r(x,y)r(y,z)\). Equality in the latter forces any coordinate attaining \(r(x,z)\) to attain both shorter ratios. A coordinate shared by both shorter ratios also forces equality. [Ratio.lean](../DoubleSix/Ratio.lean) checks the algebra and convergence.

Taking logarithms connects this to the published theory of sup-norm nonexpansive maps and order-preserving homogeneous maps. See Lemmens and Scheutzow, [On the dynamics of sup-norm nonexpansive maps](https://kent.ac.uk/smsas/personal/bl81/topical2.pdf), in particular Theorems 4.2 and 5.2, and Akian, Gaubert, Lemmens and Nussbaum, [Iteration of order preserving subhomogeneous maps on a cone](https://arxiv.org/abs/math/0410084), Section 6. The general interior period bound in dimension six is \(\binom63=20\). Our proof adapts the extreme-pair argument of Lemmens and Scheutzow and uses the actual delays to reduce possible periods. The Lean proof does not import a periodic convergence theorem.

Let \(K\) be the set of subsequential limits of the orbit. This is nonempty and compact. Write \(X_j\) for its generating trajectory. For \(x,y\in K\) take \(X_{n_i}\to x, X_{m_i}\to y\) with \(m_i\ge n_i\). Both ratios comparing \(F^{m_i-n_i}x\) and \(X_{m_i}\) tend to one by nonexpansion and the convergences. Thus the forward orbit of every \(x\in K\) is dense in \(K\). Continuity and compactness give \(F^j K=K\) for every nonnegative \(j\). See [Hull](../DoubleSix/Hull.lean) and [Isometry](../DoubleSix/Isometry.lean).

For fixed \(j\), \(r(x,F^j x)\) is nonincreasing along any orbit, so by density it is constant on \(K\). Taking limits in the second argument shows
\[
 r(F^i x,F^i y)=r(x,y) \quad(x,y\in K).
\]
For any \(x,y,z\in K\), translate \(x\) toward \(z\) by such iterates. On a subsequence \(F^{i_k}x\to z\), \(F^{i_k}y\to w\) for some \(w\in K\). Passing to the limit gives
\[
 r(z,w)=r(x,y),\quad r(w,z)=r(y,x),\quad r(y,w)=r(x,z).
\]
It follows that distinct points of \(K\) are incomparable. Otherwise \(x\le y\) with \(x\ne y\) could be translated to \(z\le w\) with \(z\ne w\) for a point \(z\) maximizing the sum of its coordinates, a contradiction.

## A single binary signal

Call \((x,z)\) initial if there is no \(u\in K\), \(u\ne x\), such that
\[
 r(u,z)=r(u,x)r(x,z).
\]
Mark \(x\) by one if an initial pair \((x,z)\) exists with \(r(x,z)=x_0/z_0\), and by zero otherwise.

Fix distinct \(x,y\). Among \(z\in K\) with \(r(x,z)=r(x,y)r(y,z)\), choose a maximizer of \(r(x,z)\). The feasible set is compact and contains \(y\). Then \((x,z)\) is initial. Indeed a preceding \(u\) as above would give, on translating \(u\) to \(z\) and \(x\) to \(w\),
\[
 r(x,w)=r(u,z)=r(u,x)r(x,z)=r(z,w)r(x,z)>r(x,z).
\]
Both triangle inequalities through \(y,z\) must be tight, so \(w\) is feasible, a contradiction.

If the maximum for \(r(x,z)\) occurs at coordinate zero then \(x\) is marked and \(y\) is unmarked. Otherwise a witnessing initial pair \((y,w)\) would share this maximizing coordinate with \((x,y)\), producing the forbidden preceding point \(x\). The argument applies simultaneously at every forward time because the iterates on \(K\) are surjective directed isometries. [Mark.lean](../DoubleSix/Mark.lean) gives the exact quantifiers. In particular the same witness \(z\) works at all later times.

## Two sets of observation times

Observe the one-bit signal along the orbit of a point in \(K\). For any ordered pair of distinct starting points, look at their signals at times 0 through 5. At time 5 some coordinate attains the full ratio for the first point and its witness. That entry was the newest one at an earlier time between 0 and 5, inclusive. At that time the two signals are 1 and 0. Reversing the pair gives the opposite orientation at some time. Thus the two six-bit words are incomparable in coordinatewise order.

There is a second choice of six times. If at time 5 a maximizing coordinate occurs outside index 4, the separating time can be chosen in \(\{0,2,3,4,5\}\). If only coordinate 4 attains the ratio, then the new entry at time 6 cannot attain it, since its ratio is bounded by the maximum over indices other than 4. At time 6 only index 5 can attain it. At time 7 that entry has shifted out, so the new entry must attain it. Thus the observations at times \(\{0,2,3,4,5,7\}\) are also incomparable. [Delay.lean](../DoubleSix/Delay.lean).

## The finite test

Suppose a point has no return at any distance \(1,2,3,4,6\). The same holds at each later time by injectivity. Any pair of the above observation sets separated by one of those distances must produce incomparable words. In a history with the most recent bit least significant, the two masks have values 63 and 189. For each distance \(d\) intersect the history and its shift by \(d\) with each mask once both sets are in the history. Reject if the bitwise intersection of those two masked values equals either of them.

[The kernel check](../DoubleSix/BitCycle.lean) grows histories by appending either bit, pruning when a condition fails. No length 16 history survives. [Separate Python verification](../scripts/phase_masks.py) starts each length 16 string from scratch and compares the individual bits in time order. There are 40 survivors at length 15, so just shortening this local test would not suffice. The first mask alone leaves 1,234 histories of length 16. [Measured run](../benchmarks/period-masks.txt).

Consequently every point of \(K\) has an allowed return. Take one period \(d\). The constancy of \(r(x,F^d x)\) shows it fixes every point of \(K\). For a cluster point of the subsequence at multiples of \(d\), nonexpansion toward that point gives convergence of the whole subsequence. Continuity gives all the other phases. [Periodic.lean](../DoubleSix/Periodic.lean) verifies this argument. Since every possible \(d\) divides twelve and every limit is positive, division gives the common twelve-score ratio stated at the start.

The list of five possible periods is sharp for general sparse opening laws. The abstract operator \(H(v)=v_d/2\) gives \(P_n=2^{-\lceil n/d\rceil}\) and \(t=2^{1/d}\). Its rescaled values have least period \(d\). This is a mathematical example about the hypotheses alone.
