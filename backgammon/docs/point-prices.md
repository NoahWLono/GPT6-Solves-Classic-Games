# Standard match play at all opening scores

This page gives two pairs of **rigorous bounds** for the full 24-point, fifteen-checker game. They apply at a fresh game, before Crawford has been used, with \(n,m\) positive points to go. Write \(F_m(n)\) for the first player's match-winning probability. Follow [the tournament rules model](rules.md). Any exponent cap \(k\ge1\) works, including a cap high enough never to bind. No bound uses play statistics or an evaluation engine.

For stronger parameter-free bounds see the [score monotonicity and reflection theorems](envelope.md) and the kernel-checked table through 25-away.

## Numerical bounds from the scores alone

Define \(R_p(n,m)\) as the probability of getting \(n\) successes before \(m\) failures in independent trials of success probability \(p\). Stop at the first boundary, with \(R_p(0,m)=1\) and \(R_p(n,0)=0\) for positive \(n\). Write \(d(n)=\lceil n/6\rceil\).

\[
 \boxed{R_{1/2}(n,d(m))\ \le\ F_m(n)\ \le\ R_{1/2}(d(n),m).}
\]
At equal scores the exact answer is \(1/2\). For example the bounds are \(1/131072\) and \(5/16\) at 17-away versus two-away. The width at such scores is a limitation of this comparison.

**Proof.** The second player can forgo all voluntary offers. There can then be at most one take. Every loss of the first player costs at least one point, and every victory gains at most six. To control probabilities rather than assume anything about independent outcomes of actual games, let
\[
 A=R_{1/2}(d(n)-1,m),\quad B=R_{1/2}(d(n),m-1).
\]
The induction hypotheses bound any first-player victory by \(A\), and a loss by \(B\). Here \(A\ge B\). A fair signed game with all wins paying \(A\) and losses paying \(B\) is worth \((A+B)/2\) at the opening. On an offer the second player can always take, leaving those payoffs unchanged in the comparison game. Hence \(F_m(n)\le(A+B)/2\), the advertised upper bound.

At the Crawford boundary let \(C_n\) be the probability at \(n\)-away against one during Crawford, \(P_n\) that probability after Crawford. The [one-game law](series.md) gives \(C_n\le P_n\le P_{n-6}/2\), with subscripts saturated at zero. Induction gives \(C_n\le2^{-d(n)}\). Conversely a fair game against one-away yields \(C_n\ge P_{n-1}/2\ge2^{-n}\) by the minimum win award. Thus \(F_m(1)=1-C_m\le1-2^{-m}\) as required. Interchange the players to get the lower bound. [Proof in Lean](../DoubleSix/FairRace.lean).

For an exact integer computation set
\[
 T(n,0)=1,\qquad T(n,b+1)=2T(n,b)+{n+b\choose b+1}.
\]
Then \(R_{1/2}(n,b+1)=T(n,b)/2^{n+b}\). This follows by summing the disjoint events of winning after exactly \(i=0,\ldots,b\) failures. [Integer endpoints in Lean](../DoubleSix/FairCount.lean).

## A comparison with the correct exponential rate

Use the [post-Crawford opening operator](series.md) \(H\) and the unique \(t\in[2^{1/6},2]\) with \(H((t^j)_j)=1\). Let
\[
 p=1/t,\qquad a=\frac{(1-p^6)(1-p^2)}6,\qquad L=\frac{1}{2t^5},
 \qquad S(n,b)=\sum_{i=0}^b {n+i-1\choose i}a^i
\]
for positive \(n\), with \(S(0,b)=1\). For **all** positive \(n,m\),
\[
 \boxed{L p^n S(n,\lfloor(m-1)/6\rfloor)
      \ \le\ F_m(n)\ \le\
        R_p(n,m) = p^n\sum_{i=0}^{m-1}{n+i-1\choose i}(1-p)^i .}
\]
[Full Lean theorem](../DoubleSix/RaceFloor.lean) with the [finite sum identities](../DoubleSix/Pascal.lean). The numerical value of \(p\) for standard backgammon is unknown here. It is common to every positive exponent cap. For fixed \(m\) the lower polynomial degree is \(\lfloor(m-1)/6\rfloor\), the upper degree \(m-1\). The [earlier bounds](strips.md) still apply. In particular \(F_m(n)\ge P_n\) for \(m\ge2\).

### Upper bound

Write \(R=R_p\). The growth of all possible win prices is limited by a **single affine function**. For every \(j\ge0\),
\[
 R(n-j,m) \le (R(n,m)-R(n,m-1))t^j+R(n,m-1).
\]
To see this, subtract \(R(n,m-1)\) from the one-step recurrence at \(n-i\). Use \(R(n-i,m-1)\ge R(n,m-1)\). Each backwards step can increase the resulting difference by at most a factor \(t\). This includes overshoots by natural subtraction. [Formal scalar argument](../DoubleSix/Bernoulli.lean).

Use the affine function as a change of units in \(H\). Suppress voluntary offers by the second player. A win by \(j\), including a pass, lies below the affine image of \(t^j\) by score induction. A loss lies below the affine image of zero. Nonnegative slope permits comparison through every checker decision, response and expectation. At the opening use \(H((t^j)_j)=1\) to obtain \(R(n,m)\). At \(m=1\) the earlier price law gives \(C_n\le t^{-n}\). At \(n=1\) use \(C_m\ge2^{-m}\ge(1-p)^m\). [Formal induction](../DoubleSix/RaceCeiling.lean).

### Lower bound

Use normalized prices \(t^n F_m(n)\) and first consider \(m\ge7,n\ge3\). Write \(b+1=\lfloor(m-1)/6\rfloor\) and
\[
 x=L S(n,b+1),\quad y=L S(n,b),\quad e=(1-p^2)y,\quad s=x-e.
\]
The aim is to secure \(x\). Since \(0\le y\le x\), the affine functions
\[
 u(z)=sz+e,\qquad w(z)=t^2s z
\]
are nondecreasing. Compare the actual game against \(H\) in units \(u\), changing to \(w\) in one particular reply.

* Start in corresponding center states. Honor simulated trailer offers when available and follow any take with the required roll. If the leader makes an extra offer from the center, accept and retain the trailer's two cube. Any later simulated trailer offer can be treated as accepted. There is no need for another real offer with this ownership. Real trailer awards \(j\) are at least their simulated awards \(i\).
* At stake two owned by the leader, a redouble gives the trailer a pass worth at least \(y\), or a take that changes the comparison to \(w\). At every continuation \(z\),
\[
 u(z)=(1-p^2)y+p^2 w(z)\le\max(y,w(z)).
\]
  The better of the two replies suffices. At stake four owned by the trailer there is no further real offer in this comparison.
* A loss at stake one or two costs at most six, thus has real normalized continuation at least \(y\ge u(0)\). At four use just nonnegativity, \(w(0)=0\).

For the winning cases use
\[
 S(n,b+1)=S(n-1,b+1)+aS(n,b).
\]
Monotonicity and telescoping give \(x-LS(n-j,b+1)\le ja y\). For \(1\le j\le6\), the average of the first \(j\) terms of the geometric sequence \(1,p,\ldots\) is at least the average of the first six. Therefore \(ja\le (1-p^j)(1-p^2)\), proving
\[
 u(t^i)\le u(t^j)\le t^j LS(n-j,b+1),\qquad 1\le i\le j\le6.
\]
At four, the simulated board award is \(2f\) and the real one is \(4f\), \(1\le f\le3\). The first four points satisfy \(s\le LS(n-4,b+1)\). Every subsequent four points cost at most a factor \(t^2\), by the same inequality with \(y\le x\) at the reduced score. Thus \(w(t^{2f})\le t^{4f}LS(n-4f,b+1)\). [Scalar proofs](../DoubleSix/Spread.lean) and [the resulting prices](../DoubleSix/Credit.lean).

For an overshoot, both \(u(t^i)\) and \(w(t^{2f})\) are bounded by \(x t^8\). Put \(q=1-a\). We have \(q\ge5/6,\ q^2\ge p\), and \(q^n S(n,b)=R_q(n,b+1)\le1\). Hence \(S(n,b+1)\le 2t^{n-3}\) for \(n\ge3\), using \((6/5)^3<2\). This gives \(x t^8\le t^n\), as needed. At scores one and two \(S(n,b+1)\le t\), so \(L S(n,b+1)\le t^n2^{-n}\) by \(t^6\ge2\). For \(m\le6\) use \(F_m(n)\ge P_n/2\) and \(P_n\ge t^{-n-5}\). [Boundary estimates](../DoubleSix/Cushion.lean).

These comparisons survive the cyclic checker game. [Duplex](../DoubleSix/Duplex.lean) applies the comparison to finite Bellman iterates and takes the uniformly stopping limit. [Insurance](../DoubleSix/Insurance.lean) checks each occurrence of the related rights against the standard game. At the opening \(u(1)=x\), which completes the simultaneous score induction.

## Reader and verification boundary

```
python3 src/match_bounds.py 17 2 --exact
python3 src/match_bounds.py 1000000 3
python3 src/match_bounds.py 1000 8 --p-range 7/10 71/100
python3 -m unittest discover -s tests -p test_match_bounds.py
```

Set `PYTHONPATH=src` for the test command. The last numerical example is **conditional on a hypothetical interval** for \(p\), chosen just to demonstrate the reader. Only the unconditional line applies without that hypothesis. For \(\ell\le p\le u\) use the upper race at \(u\), and the lower sum with \(\ell^{n+5}/2\) and \(a(u)\). Each comparison follows by monotonicity of the nonnegative sums or the Bernoulli success event. Intersect the bounds in both orientations. [Examples](../benchmarks/match-bounds.txt) and [tests](../benchmarks/match-bounds-tests.txt).

[The reader](../src/match_bounds.py) uses directed integer decimal arithmetic. `--exact` emits hexadecimal numerators divided by powers of two for the unconditional endpoints. Large exponents need no decimal expansion of a denominator. For \(m>10000\) terms the displayed decimal estimates can be widened for speed. With \(N=n+m-1,\ i=m-1>0\) the binomial mass at exactly \(i\) failures for failure probability \(i/N\) is a largest term, hence at least \(1/(N+1)\). Multiply by the likelihood ratio
\[
 B=(pN/n)^n ((1-p)N/i)^i .
\]
Then \(B/(N+1)\) is a lower bound. When \(i/N\le1-p\), that ratio is maximal at \(i\) among counts \(0,\ldots,i\), so \(B\) is an upper bound. Otherwise use one. Player exchange reduces work when possible. The exact dyadic mode does not truncate.

The Lean proofs establish mathematical endpoints at the full opening, including the exact integer recurrence. Python evaluation and rounding have executable tests, with the displayed decimal intervals relying on the implementation. Neither the theorem nor the reader gives a full optimal fifteen-checker strategy.
