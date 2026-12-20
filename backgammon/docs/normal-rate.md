# Quantitative normal approximation and comeback chances

The [score-dependent shift](relative.md) sharpens the uniform error to order \( (1+\log t)/\sqrt t \) and gives relative accuracy through deficits of size \(o(t^{2/3})\). The two-parameter estimate on this page is a step in that proof.

Use the actual standard opening before Crawford, fixed maximum stake \(2^k\), optimal checker and cube play, and points to go \(n,m>0\). Put \(x=n-m,\ t=n+m,\ y=x/\sqrt t\). We use \(D=3\cdot 2^k\), \(S=D+25\), and the rational [neutral coefficient](heat.md) \(\sigma=\sigma_k\). Let \(G\) and \(\phi\) denote the Gaussian survival function and density with variance \(\sigma\). The estimates here concern the opening value. They require no numerically evaluated standard opening.

## Results

Theorem [Heat.full](../DoubleSix/HeatModerate.lean) proves the uniform limit, a rate and the following moderate-deviation limit with the **same** coefficient.

* For a constant \(K_k\) and **all** scores,
  \[
    |F_k(n,m)-G(y)|\le K_k{(1+\log t)^2\over\sqrt t}.
  \]
* Along every sequence of positive scores with \(x/\sqrt t\to+\infty\) and \(x/t\to0\),
  \[
    \lim {-t\log F_k(n,m)\over x^2}={1\over2\sigma_k}.
  \]

By exchange the second statement applies also to the loss probability of a player ahead. In particular, a deficit asymptotic to \(c\,t^{3/4}\) for \(c>0\) gives log win probability asymptotic to \(-c^2\sqrt t/(2\sigma_k)\). An absolute error bound alone would not give this information. Neither the constant \(K_k\) nor the standard opening coefficient is evaluated here. The proof does not let \(k\) increase arbitrarily with the score.

## A two-parameter comparison

There exists a constant \(A\ge1\) depending only on the cap such that for **every** \(b\ge1,\ M=Ab^2\le t\), putting
\[
 a(t)=M(4+\log(t/M)),\qquad \epsilon=\exp(-b^2/(2S)),
\]
one has
\[
 G\left({x+a(t)\over\sqrt t}\right)-\epsilon
 \le F_k(n,m)\le
 G\left({x-a(t)\over\sqrt t}\right)+\epsilon.                 \tag{1}
\]
A single choice of \(b\) is maintained throughout the induction for the desired final score.

**Relative error for one game.** Write \(s=1/\sqrt t\). On \(|y|\le b,\ bs\le1,\ js^2\le1/2,\ |z|\le D+1\), the cubic error in
\[
 G((y-zs)/\sqrt{1-js^2})=
 G(y)+s\phi(y)[z+sy(z^2-\sigma j)/(2\sigma)]
      +E
\]
is bounded by \(C\phi(y)b^2s^3\). To see this, at a parameter \(0\le r\le s\), set \(q=ry,\ L=(1-jr^2)^{-1/2},\ Y=(y-zr)L\). The density ratio depends only on
\[
 Y^2-y^2=L^2(jq^2-2zq+z^2r^2).
\]
In the third derivative from the [uniform proof](heat.md), \(Y'\) is a polynomial in \(j,z,L,r,q\), and so is \(rY\). The quantities \(Y/b,Y''/b,Y'''/b\) are polynomials after also adjoining \(1/b,y/b\). Consequently the third derivative divided by \(b^2\phi(y)\) extends to a continuous function of the seven bounded coordinates \(j,z,L,r,q,1/b,y/b\) on a compact box. Apply the same three mean-value estimates. [Algebra and compactness](../DoubleSix/GaussBox.lean), [relative remainder](../DoubleSix/GaussRelative.lean).

**Moving the argument.** Increase \(A\) so \(bs\le\min(1,\delta,1/(4D+2))\) and \(M\ge2Cb^2\) whenever \(t\ge M\), where \(\delta\) is the radius of the neutral interval. For each actual signed outcome \(z=\pm j\), replace \(z\) by \(z+\rho\), with \(\rho=M/t\le1\). This increases the quadratic approximation by
\[
 s\phi(y)\rho\left[1+{sy\over 2\sigma}(2z+\rho)\right]
 \ \ge\ s\phi(y)\rho/2\ \ge\ C\phi(y)b^2s^3.
\]
The unshifted quadratic prize is neutral relative to \(G(y)\). Componentwise comparison with the shifted prizes therefore gives
\[
 U(x,t)\le H_k\big((U(x-\rho-z,t-j))_{p,j}\big), \qquad U(x,t)=G(x/\sqrt t),
\]
on the stated central window, with \(t\ge2D\). [Offset lemma](../DoubleSix/HeatTilt.lean).

**Score induction.** Increase \(A\) further so \(M\ge4b^2,\ M\ge 2(2D+R)\), where \(R\) is the [exponential buffer](cap-entropy.md). Prove the left side of (1) by induction on total score over all \(t\ge M\). If \((x+a(t))/\sqrt t\ge b\), the Gaussian upper tail suffices, including every case \(m\le M+D\). If the shifted argument is at most \(-b\), or \(n\le D\), then \(m-n-R\ge b\sqrt t\) and the exponential bound applied to the opponent suffices. In the remaining cases \(n,m>D\) and every child total is at least \(M\). Use the offset lemma at \(x+a(t)\). Since
\[
 a(t)-a(t-j)=M\log(t/(t-j))\ge M/t,
\]
each shifted child is bounded by the corresponding child price plus \(\epsilon\). Monotonicity and preservation of additive constants propagate precisely this same error. Exchange proves the upper comparison. [Window and edges](../DoubleSix/HeatWindow.lean), [phase bounds](../DoubleSix/HeatDrift.lean), [induction](../DoubleSix/HeatPhase.lean), [two-sided comparison](../DoubleSix/HeatBand.lean).

## Two choices of window

1. Set \(b^2=2S(1+\log t)\). Now \(\epsilon\le1/\sqrt t\), \(a(t)\le 8AS(1+\log t)^2\) when \(M\le t\), and \(G\) is globally Lipschitz. If \(M>t\), bound the error by one. This proves the [uniform rate](../DoubleSix/HeatRate.lean).
2. Set \(b=4Sy,\ B=A(4S)^2,\ u=x/t\), so \(M=By^2\). Eventually \(M\le t\) and
   \[
   {a(t)\over x}=Bu\left(4+\log {1\over Bu^2}\right)
       \le d:=4B\sqrt u\ \longrightarrow 0.
   \]
   Here \(\epsilon\le\exp(-4y^2)\). Bounding \(G(z)\) below by \(\phi(z+1)\) for positive \(z\), and above by \(\exp(-z^2/(2\sigma))/2\), absorbs this error. More explicitly, once \(y\ge2,\ d\le1/2,\ \phi(0)(1+2y^2)\ge2\),
   \[
   {(1-d)^2\over2\sigma}-{\log 2\over y^2}
      \ \le\ {-\log F_k(n,m)\over y^2}\ \le\
   {(1+d+1/y)^2\over2\sigma}-{\log(\phi(0)/2)\over y^2}.
   \]
   The [shift estimate](../DoubleSix/HeatSpeed.lean), [tail estimates](../DoubleSix/GaussSandwich.lean), [log comparison](../DoubleSix/GaussModerate.lean), [squeeze](../DoubleSix/GaussLimit.lean) and [match conclusion](../DoubleSix/HeatModerate.lean) give the claimed limit.

Reproduce with `lake build DoubleSix.HeatModerate`. The only axioms reported by the final theorem are Lean's propositional extensionality, classical choice and quotient soundness. No numerical certificate or engine evaluation enters the proof.
