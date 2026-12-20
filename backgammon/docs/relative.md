# Relative comeback probabilities in long capped matches

Fix a cube cap \(2^k\), including \(k=0\), and let \(F=F_k(n,m)\) denote the optimal chance to win the match at the ordinary fifteen-checker opening, with \(n,m>0\) points to go before Crawford. Keep the entire cube, scoring and Crawford rules at all future scores. Use the notation

\[
 t=n+m,\quad x=n-m,\quad y=x/\sqrt t,\quad D=3\cdot2^k,\quad K=1+8D^2 .
\]

Let \(G,\phi\) be the Gaussian survival function and density of variance \(\sigma=\sigma_k\), the [unique rational neutral coefficient](heat.md). The results below apply to **optimal match play**. They require neither independence of successive game awards nor a stationary distribution of actions.

## What the kernel checked

[Warp.solution](../DoubleSix/WarpLimit.lean) combines the following bounds and limits.

1. There is \(C\ge1\) depending on \(k\) alone for which, **at all positive scores**, setting \(a=C[K(1+\log t)+x^2/t]\),
   \[
   G((x+a)/\sqrt t)\le F\le G((x-a)/\sqrt t).                  \tag{1}
   \]
2. A second constant \(B\) depending only on \(k\) gives the uniform bound
   \[
   |F-G(y)|\le B\,(1+\log t)/\sqrt t .
   \]
3. As \(t\to\infty\) along **every** sequence with \(|x|^3/t^2\to0\),
   \[
                  \frac{F}{G(y)}\longrightarrow1 .
   \]
   By player exchange this holds also for the complementary probabilities. For instance, deficits of order \(t^{3/5}\) are included even though the chance tends to zero exponentially in \(t^{1/5}\).
4. The [earlier logarithmic asymptotic](normal-rate.md) also applies beyond the relative range. For \(x/\sqrt t\to+\infty\) and \(x/t\to0\), the ratio \(-\log F/y^2\) tends to \(1/(2\sigma)\).

The constants have not been numerically determined for the full game. There is no claim that one set of constants works as the cap grows, or that the exponent \(2/3\) is sharp. These are statements about the opening at different scores, without an exact table of all checker states.

## Why the shift can depend on the score

The [earlier induction](normal-rate.md) kept the width of a comparison window fixed through an entire match. The present proof instead uses a term \(Cx^2/t\) in the argument. When the game award moves the score, this term rescales all signed point awards to first order. Because a common positive scale commutes with every legal choice and every dice expectation, that rescaling can be included in the exactly neutral auxiliary game.

First fix a small number \(d>0\). Put \(W=\sqrt t+|x|\). On a sufficiently narrow cone \(W/t\le\eta(d)\), the older two-parameter bound implies
\[
                  G((x+2dW)/\sqrt t)\le F.                  \tag{2}
\]
To see this, choose the older window proportional to \(w=W/\sqrt t=1+|y|\). The old shift divided by \(W\) is uniformly small as \(W/t\) tends to zero. Make it at most \(d\). For \(0<d\le1/2\), moving from \(y+dw\) to \(y+2dw\) decreases survival by at least \(d\phi(0)e^{-2w^2}\). A sufficiently large fixed proportionality constant on the window makes the old additive tolerance smaller than this decrease. [Shift inequality](../DoubleSix/GaussShift.lean) and [cone proof](../DoubleSix/WarpOuter.lean).

Outside the cone, \(a\ge CW^2/(2t)\). Choose \(C\) large enough that \(x+a\ge2\sigma t\). The lower bound then follows from \(G((x+a)/\sqrt t)\le e^{-t}\le2^{-n}\le F\). The last inequality follows by applying the [coin comparison](../DoubleSix/HeatCoin.lean) to the other player's match chance, with upper bound \(1-2^{-n}\) for positive scores. This deals with all boundary scores, including small \(t\). [Details](../DoubleSix/WarpCost.lean).

## Pointwise gain in the remaining region

It remains to prove the lower bound in (1) when \(a<2dW\). Put
\[
 s=t^{-1/2},\quad u=x/t,\quad q=a/t,\quad
 Y=(x+a)/\sqrt t,\quad r=1+2Cu,\quad \alpha=(u+q)/(2\sigma).
\]
Then \(C(s+|u|)\le4d,\ q\le2d(s+|u|)\). Choose \(4d(D+1)\le1/100\) and \(8d\) at most the radius of exact neutrality. In this region both players need strictly more than \(D\) points. Thus a game awarding \(1\le j\le D\) with signed result \(z=\pm j\) changes the arguments to \(x-z,t-j\), before Crawford.

Write \(a'\) for the shifted cost at that child. The [child inequality](../DoubleSix/WarpStep.lean) is
\[
 x-z+a'\le x+a-z',\qquad z'=rz+g,\qquad g=C(s^2-ju^2).
\]
Indeed
\[
 \frac{(x-z)^2}{t-j}=\frac{x^2}{t}+ju^2-2uz+\frac{(z-ju)^2}{t-j}.
\]
The last term is at most \(8D^2/t\). The logarithmic shift contributes at least \(K/t\) before multiplication by \(C\), leaving \(1/t\) to spare.

The second order Taylor term for the price at shifted award \(z'\) is
\[
 G(Y)+s\phi(Y)\{z'+\alpha[(z')^2-\sigma j]\}.
\]
Compare it to the neutral prize
\[
 G(Y)+sr\phi(Y)\{z+r\alpha[z^2-\sigma j]\}.
\]
The difference, divided by \(s\phi(Y)\), is exactly
\[
 g\,[1+\alpha(2rz+g)] + 2C(1+Cu)u(u+q)j
 \ \ge\ \tfrac C4(s^2+u^2).
\]
The second term pays for the negative \(-Cju^2\) inside \(g\). This identity uses \(z^2=j^2\). For the inequality use \(|Cu|\le1/8\), \(|q|j\le(s+|u|)/100\) and \(|\alpha(2rz+g)|\le1/4\). [Algebra](../DoubleSix/WarpGain.lean) and [smallness tests](../DoubleSix/WarpZone.lean).

Here \(r>0\), \(|r\alpha|\) is in the neutral interval, \(|z'|\le2D+1\), and \(s(1+|Y|)\le2(s+|u|)\). The [relative Taylor estimate](../DoubleSix/GaussRelative.lean) has remainder at most \(N\phi(Y)(1+|Y|)^2s^3\), for a constant independent of \(C\). Choosing \(C\ge32N\) makes the gain cover this error for every outcome. Apply monotonicity to the whole game. Its neutral prize value is exactly \(G(Y)\). [One-game comparison](../DoubleSix/WarpLocal.lean). Induction on \(t\) now proves the lower bound everywhere and exchanging the two players gives the upper bound. [Global proof](../DoubleSix/WarpGlobal.lean).

## Absolute and relative estimates

For the [uniform estimate](../DoubleSix/WarpUniform.lean) use \(b^2=2(D+25)(1+\log t)\). When \(|x|\ge b\sqrt t+R\), with the fixed [exponential buffer](cap-entropy.md) \(R\), the smaller-side win chance and the corresponding Gaussian probability are both at most \(1/\sqrt t\). Else \(x^2/t\le 2b^2+2R^2\), so (1) and the global bound on \(\phi\) give the stated order.

For relative control integrate the density over a length \(1/(1+|y|)\) to get \(\phi(y)/G(y)\le e^2(1+|y|)\). Applying the mean value theorem to \(\log G\) gives, for \(b=a/\sqrt t\),
\[
             |\log(F/G(y))|\le e^2(1+|y|+b)b.
\]
[Hazard bound](../DoubleSix/GaussHazard.lean). A simpler bound, [proved explicitly](../DoubleSix/WarpLog.lean), is \(e^2(Q+Q^2)\) with
\[
 Q=C\left(\frac{256K^2}{t^{1/4}}+\frac{4|x|^3}{t^2}\right).
\]
This gives the relative limit by continuity of the exponential. Run `lake build DoubleSix.WarpLimit` to replay all implications. No backgammon evaluations, fitted constants or simulation inputs enter these proofs.
