# A rational response coefficient for capped matches

Let the largest allowed cube be \(2^k\), including \(k=0\) for no doubles, and put \(D=3\cdot 2^k\). Keep all fifteen checkers and all twenty-four points. At a fresh opening with both scores more than \(D\) away, the set of legal moves and cube actions in this game is independent of the scores. Write \(H_k(P)\) for its value to player zero with arbitrary prizes \(P(p,j)\) for player \(p\) winning \(j\) points. These are always signed from player zero's perspective. A drop also counts as winning the old stake. The chance of winning a match is \(F_k(n,m)\) in [points-to-go coordinates](point-prices.md). Then

\[
 F_k(n,m)=H_k\big((F_k(n-j,m),F_k(n,m-j))_{1\le j\le D}\big)
 \quad\text{for }n,m>D.
\]

All results below concern this operator with the actual standard opening and optimal play including the cube. They require no fitted game-outcome probabilities.

## A locally exact identity

Set \(z(p,j)=(-1)^p j\) and \(q_\sigma(p,j)=j^2-\sigma j\). For every \(k\) there is a **unique** number \(\sigma_k\) with

\[
   H_k(z+u q_{\sigma_k})=0
   \quad\text{throughout some interval }[-\delta,\delta],\quad\delta>0.
\]

It is **rational** and \(1\le\sigma_k\le D\). At the ordinary fair payout \(z\), both players can have tied choices. The coefficient allows optimal play to change at the tie. A ratio of moments under arbitrarily chosen optimal money policies need not be a certificate for it.

### Proof

1. The two-game comparison theorem gives monotonicity, preservation of nonnegative affine changes in prizes, and the uniform Lipschitz bound with constant one. Only \(2D\) coordinates need checking. Player exchange negates the value if one exchanges players and negates their prizes. Hence \(H_k(z)=0\).
2. Values are affine on segments between points sharing one of finitely many labels. Record the decisions witnessing the min and max operations in every checker, opening and cube calculation using the solved vector. The convex combination of two vectors with matching labels satisfies every Bellman equality, even around cycles. Fixed point uniqueness identifies the new vector. This also covers equality of competing choices.
3. From **any** fixed prize schedule \(p\), all sufficiently short segments are affine starting at \(p\), simultaneously in every direction. Discard labels whose closures omit \(p\). A neighbourhood misses all these labels because there are only finitely many. For a remaining endpoint \(q\), its label's closure contains \(p\). Pass to the closure in the segment equality for that fixed \(q\) using continuity.
4. At \(u>0\) the test value is continuous and decreases by at least \(u\Delta\) when \(\sigma\) increases by \(\Delta>0\), since every award has \(j\ge1\). The signs at \(1,D\) bracket zero. Choose \(u\) small enough that **all** these endpoints are in the previous neighbourhood of \(z\). This is possible by continuity in the two coefficients of \(j^2,j\) at zero. The unique root now works on the segment from \(0\) to \(u\), and on its reflection by player exchange.
5. Choose a rational positive scale in that segment. The value at any rational candidate slope is rational by the [finite full-board solver](../DoubleSix/Exact.lean). Apply step 3 again, this time from the root, to find a short interval to its right with exactly affine value. Take any two distinct rational slopes \(b,c\) in it. If their values are \(B,C\), strict decrease gives \(B\ne C\), and the root is \((bC-cB)/(C-B)\).

This last argument proves rationality without giving a search tolerance for numerical interpolation. Two nearly collinear observations, or two equal answers at successive scales, do not certify that the segment is valid all the way to zero.

### Verification map

| Statement | Lean source |
|---|---|
| Scores, affine comparison, reflection | [HeatPrice](../DoubleSix/HeatPrice.lean) |
| Finite labels for all convex weights | [Cell](../DoubleSix/Cell.lean), [CellGame](../DoubleSix/CellGame.lean) |
| Local segments and continuity | [HeatStar](../DoubleSix/HeatStar.lean) |
| Strict decrease and unique root at each positive scale | [HeatRoot](../DoubleSix/HeatRoot.lean) |
| One common root near zero, both signs | [HeatScale](../DoubleSix/HeatScale.lean) |
| Exact rational oracle and rationality of the root | [HeatRational](../DoubleSix/HeatRational.lean) |

The cap is fixed here. Removing the cap as the match length grows would require bounds uniform in \(k\) or another argument. No numerical value for the full starting position is asserted.

## From a local inequality to a uniform normal approximation

Write \(G_\sigma\) for the survival function of a centred normal random variable of variance \(\sigma\). The elementary construction in [GaussArea](../DoubleSix/GaussArea.lean), [GaussMass](../DoubleSix/GaussMass.lean) and [GaussTail](../DoubleSix/GaussTail.lean) starts from \(g(x)=\exp(-x^2/(2\sigma))\). For \(x\ge0\), take the supremum \(A(x)\) of \(f(x)\) over functions with \(f(0)=0\) and \(f(b)-f(a)\le (b-a)g(a)\) whenever \(0\le a\le b\). Extending at \(a\) by slope \(g(b)\) up to \(b\) and then by a constant proves the reverse estimate \((b-a)g(b)\le A(b)-A(a)\). This specifies the usual area. For \(\sigma\ge1\), the inequality

\[
  g(i) \le 12\sigma/(i+1)-12\sigma/(i+2)\quad (i\ge0)
\]

gives a positive finite half-integral \(M=\sup_{x\ge0} A(x)\). Extend \(A\) oddly and set \(G_\sigma(x)=1/2-A(x)/(2M)\). Its tails, symmetry, and global Lipschitz constant \(1/(2M)\) follow from the area bounds.

Put \(t=n+m\), \(x=n-m\) and \(U(x,t)=G_\sigma(x/\sqrt t)\). The [uniform comparison theorem](../DoubleSix/HeatUniform.lean) has one analytic hypothesis. Suppose for all real \(x\) and all sufficiently large \(t\),

\[
 U(x,t) \le H_k\big((U(x-z(p,j),t-j))_{p,j}\big)+Ct^{-3/2}.
 \tag{1}
\]

Then for each \(\epsilon>0\), all positive \(n,m\) with sufficiently large sum satisfy \(|F_k(n,m)-U(n-m,n+m)|\le\epsilon\). Only a lower comparison is needed in (1). This implication holds independently of how (1) is obtained.

**Score edges.** A [one-game upper comparison](../DoubleSix/HeatCoin.lean) bounds the opening chance by \((a+b)/2\) whenever \(0\le b\le a\) and all win and loss payments are bounded by \(a,b\) respectively. The minimizing player can take every offer and refrain from offering. Against prizes depending only on the winner this leaves a fair game. This argument is valid at every Crawford status, even without a cube. If \(q>1\) satisfies \(q^D\le3/2\), the [geometric envelope](../DoubleSix/HeatBound.lean) \(B=2^m/q^n\) pays at most \(3B/2\) on wins and \(B/2\) on losses, counting terminal payments. Score induction proves \(F_k(n,m)\le B\). Thus for \(n\le D\) and \(m\) sufficiently large, \(F_k(n,m)\ge1-\epsilon\) by exchange.

**Global comparison.** Let \(r(t)=2C/\sqrt t\). For positive \(t-j\) and \(j\ge1\), \(r(t-j)-r(t)\ge Ct^{-3/2}\) by [elementary algebra](../DoubleSix/HeatReserve.lean). Take \(N\) large enough to apply (1), to ensure \(r(t)\le\epsilon\) for \(t\ge N\), and to apply the edge bound when \(n\le D,\ t\ge N\). A single large horizontal shift \(a\ge0\) gives \(U(x+a,t)\le\epsilon\) whenever \(m\le N+D\). Indeed \(a=2(N+D)+b^2\) suffices if \(G_\sigma(b)\le\epsilon\).

The [induction](../DoubleSix/HeatInduction.lean) proves
\[
 U(x+a,t)+r(t)\le F_k(n,m)+2\epsilon\qquad(t\ge N).
\]
The two edge estimates cover all initial cases. Otherwise every child has total at least \(N\), so the increment of \(r\) absorbs (1) through the affine comparison theorem. Removing the shift costs at most \(a/(2M\sqrt t)\). Exchange gives the other side, and \(\epsilon\) was arbitrary.

## The uniform limit for all fifteen checkers

The analytic hypothesis (1) holds. For **each fixed** \(k\), at the standard opening before Crawford, the corresponding rational \(\sigma=\sigma_k\) satisfies
\[
 \lim_{T\to\infty}\ \sup_{\substack{n,m\ge 1\\ n+m\ge T}}
 \left|F_k(n,m)-G_\sigma\!\left({n-m\over\sqrt{n+m}}\right)\right|=0.
\]
This is [Heat.central](../DoubleSix/HeatLocal.lean). The proof allows score-dependent optimal play and all contact cycles. It gives no practical numerical value for \(\sigma_k\). It also makes no assumption that the distribution of the next award is the same throughout the match.

**Expansion.** Write \(y=x/\sqrt t,\ s=t^{-1/2}\), \(\phi(y)=-G_\sigma'(y)\). For one possible game result \(z=\pm j\) set \(Y(r)=(y-zr)(1-jr^2)^{-1/2}\). Then \(Y(s)=(x-z)/\sqrt{t-j}\). At zero its first two derivatives are \(-z,jy\). For \(t\ge2D\), uniformly in \(x,z,j\),
\[
 G_\sigma(Y(s))=G_\sigma(y)+s\phi(y)
 \left[z+{sy\over2\sigma}(j^2-\sigma j)\right]+O_k(s^3).
\]

To see uniformity, put \(L=(1-jr^2)^{-1/2}\), so \(L'=jrL^3\). The first three derivatives of \(Y\) are affine in \(Y\) with polynomial coefficients in \(j,z,r,L\), all bounded for \(0\le r\le s\). The third derivative of the composition is
\[
 \phi(Y)\left[(\sigma^{-1}-Y^2\sigma^{-2})(Y')^3+
                  3Y\sigma^{-1}Y'Y''-Y'''\right].
\]
The bracket grows at most as the fifth power of \(1+|Y|\), while \(\phi(Y)(1+|Y|)^6\le (12\sigma)^3/(2M)\). Three applications of the mean-value theorem give the claimed error. See [differentiation including the origin](../DoubleSix/GaussSlope.lean), [motion](../DoubleSix/GaussMotion.lean), [growth](../DoubleSix/GaussGrowth.lean), [decay](../DoubleSix/GaussDecay.lean), [Taylor estimate](../DoubleSix/GaussTaylor.lean) and [expansion](../DoubleSix/GaussExpansion.lean).

**Return to the game.** Replace \(w=sy/(2\sigma)\) by zero if \(|w|>\delta\), leaving it unchanged otherwise. This changes a prize by at most \(2D^2 s\phi(y)w^2/\delta=O_k(s^3)\), since \(\phi(y)y^2\) is bounded. The modified expression is exactly neutral relative to \(G_\sigma(y)\) by the quadratic identity and affine comparison. Thus (1) follows by monotonicity and translation. [Clipping proof](../DoubleSix/HeatStencil.lean). [End-to-end proof](../DoubleSix/HeatLocal.lean).

[Quantitative rate and moderate deviations](normal-rate.md) sharpen the uniform limit, including deficits whose normalized magnitude tends to infinity.
