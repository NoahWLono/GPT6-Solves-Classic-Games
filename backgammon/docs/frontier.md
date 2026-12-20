# A critical ratio for standard matches

**Research note.** This page develops a reduction to one-game questions. It does not report a numerical solution of the full board. Lean proves the existence and the two score bounds, the finite characterization, rationality of \(\rho\) and strict separation from the paired-comparison threshold. An [executable exact algorithm](elimination.md) uses verified symbolic elimination. The alternative by linear programming is a mathematical argument.

At a fresh standard game write \(F_k(n,m)\) for the probability the first player wins the match, with \(n,m\) points respectively to go, before using Crawford, and cube exponents at most \(k\ge1\). Write \(A,B\) for the first and second players. The ordinary match value is obtained whenever \(2^k\ge\max(n,m)\).

Change the money reward to \(+j\) if \(A\) wins \(j\) points, and \(-rj\) if \(B\) wins them. This is a zero-sum auxiliary game. There is no Jacoby rule. A pass pays the current stake in points. At a fresh opening give **only \(B\)** a [personal limit](unlimited.md), requiring the current exponent to be strictly less than \(h\) to offer. The largest possible stake is \(2^{h+1}\), as after accepting a further double at \(2^h\) the cube belongs to \(B\). Let \(W_h(r)\) be the value to \(A\). Define
\[
 \rho=\max\{r\in[1,2]: W_h(r)\ge0\text{ for every }h\ge0\}.
\]

The following bounds hold.

1. If \(1\le r\le\rho\), \(1\le n,m\le N\) and \(N\le2^k\), then
\[
      F_k(n,m)\ge\frac{rm-n}{14N}.
\]
In particular, fixing \(1\le c<\rho\), the probability is bounded away from zero for \(m\le n\le cm\), uniformly in the score and any sufficient cap.
2. For any rational \(U/V>\rho\) with \(V>0\), there is \(q>1\), independent of \(k,n,m\), such that
\[
      F_k(n,m) q^{Vn} \le q^{U(m-1)}.
\]
This upper bound also allows insufficient caps. Hence along \(n\ge cm\) for any fixed \(c>\rho\) the match-winning probability tends to zero exponentially in \(m\).
3. The number \(\rho\) is rational, is computable in principle, and satisfies
\[
      1\le\rho< (44-9\sqrt6)/20.
\]

The last strict inequality uses the irrationality of the comparison threshold. Whether \(\rho=1\) remains open. A [sharper comparison](critical-band.md) gives \(F_k(\rho m,m)\ge\sqrt{m-1}/(56m)\) when the first score is integral and the cap is sufficient. It also proves the converse to item 2, including exclusion at equality.

## Why a threshold exists

For every \(h\), \(W_h(1)\ge0\) by comparing to the symmetric game with both players limited to \(h\). The extra option belongs only to \(A\). Each game has bounded awards. Raising \(r\) can only lower the first player's payoff, and it changes the value by at most \(3\cdot2^{h+1}\) times the change in \(r\). These facts follow directly from comparing payoffs against the same opposing strategies. Thus every feasibility set is closed, downward within \([1,2]\), and contains 1. Their intersection has a largest element.

## From tilted money to a lower bound

Fix \(N\ge1\), \(N\le2^k\), and let \(W_k(r)\ge0\) with \(1\le r\le2\). In fact only this one inequality is needed for the lower bound. Use induction on \(n+m\), holding \(k,N\) fixed, and write
\(D=rm-n\), \(M=14N\). The comparison is \(MF_k(n,m)\ge D\).

For a finished match this is immediate. When \(n\le m\), the lower bound \(F_k\ge1/2\) follows from [monotonicity and symmetry](envelope.md). If \(m=1<n\), then \(D\le0\). It remains to treat ordinary games with \(n,m>1\).

Compare the tilted game at personal limit \(k\) to this match game. Allow the following paired cube states at the same board and roller.

* Identical decoded cubes of stake at most \(2N\).
* In the match, \(A\) owns a stake \(s\ge n\) with \(s\le2N\). In tilted play, \(B\) owns a stake \(2s\).

Start with identical cubes. The comparison claims that \(D\) plus the tilted continuation is at most \(M\) times the match probability.

At identical cubes an offer by \(B\) in the match is also available in tilted play. Its stake is less than \(m\). In the other direction an \(A\) offer in tilted play at a stake less than \(n\) is legal in the match. Indeed it is then strictly below \(2^k\). Matching offers and takes stay within the first relation. If \(A\) offers at a stake at least \(n\) in tilted play, bound that offer from above by **taking**, and compare the result with rolling in the match. The stake was above one, so \(A\) had to own it. This gives exactly the second relation. In that relation the match has no \(B\) offer, and tilted play has no \(A\) offer. Extra minimizing offers in tilted play and maximizing offers in the match can only help the desired comparison.

At an ordinary paired award of \(j\) points, the change in \(D\) is \(j\) or \(-rj\), as appropriate, before saturation. A loss ending the match gives \(D-rj\le0\). A win ending it gives \(D+j\le 2N+12N=M\), since tilted stakes are at most \(4N\) and the multiplier is at most three. At unequal stakes both wins end the match, and a loss in tilted play costs at least as much as the corresponding loss in match play. These terminal comparisons use the induction hypothesis at all continuing scores. Passed doubles are included.

The same inequalities hold at checker decisions, dice averages and opening rolls. They pass to cyclic games by bounded-game convergence, starting the two probability and value calculations from constants respecting the comparison. In particular
\[
      D+W_k(r)\le M F_k(n,m),
\]
which proves the induction step. Taking \(N=\max(n,m)\) yields the stated uniform lower estimate.

## From a strict negative tilt to exponential decay

Choose \(\rho<r<U/V\) with \(r\le2\). The [paired comparison](split.md) gives \(\rho\le R_0<2\) by combining it with the preceding lower bound. Indeed if \(\rho>R_0\), choose rationals \(a/b,c/d\) strictly between in increasing order. Along \(n=ct,m=dt\) the comparison with \(U=a,V=b\) forces decay to zero, while the lower bound with \(r=\rho,N=n\) is a fixed positive constant.

Some personal limit \(h\) now satisfies \(W_h(r)<0\). Write \(L=2^h\). For a common match cap \(k>h\), use this tilted game. For \(k\le h\), use the tilted game with both sides limited to \(k\). Its opening value is at most zero by symmetry at \(r=1\) and monotonicity in \(r\). All these comparisons have points \(1\le j\le 6L\).

For some \(q>1\) sufficiently close to one and \(p>0\), on the finite range \(1\le j\le T\) with \(T\ge\max(6L,32)\) we have
\[
   q^{Vj}\le1+pj,\qquad q^{-Uj}\le1-rpj,\qquad pT\le1/4.
\]
See [the power bounds](../DoubleSix/StakeGrowth.lean). Use saturated subtraction throughout.

For \(n=0\), \(m=0\) or \(n=1<m\), the result follows from the basic probability bounds. For \(1\le m\le L\), consider \(n\ge m\), since \(n<m\) is immediate. If \(n\le4L\) then \(F_k(n,m)\le1/2\) by symmetry and monotonicity, and \(q^{Vn}\le 2\). Otherwise use the [validated plan](../DoubleSix/StakeMatch.lean) with \(a=32/31,\ b=18/19\), which gives \(F_k(n,m)a^n b^{m-1}\le1\). We have \(q^{2V}\le1+2p\le a\), \(a^2 b\ge1\), and \(n\ge4(m-1)\), so
\[
     q^{Vn}\le a^{n-2(m-1)}\le a^n b^{m-1}.
\]

Induct on the sum of scores. When \(m>L,\ n>1\), write \(H=q^{U(m-1)}/q^{Vn}\). Use the induction hypothesis at each interior award. Winning \(j\) contributes at most \(H q^{Vj}\), also when it ends the match. Losing \(j\) contributes at most \(H q^{-Uj}\), since a loss of the last point gives zero. These comparisons include both passes.

Consequently each match award is bounded by \(H(1+px)\) at signed tilted reward \(x\). Match every maximizing offer in the comparison game, and every minimizing offer of the comparison game in the match. This is possible because \(m>L\), and in the \(k>h\) comparison the only way to reach exponent \(h+1\) is with \(B\) owning. Compare the same checker options, and pass to the cyclic limit as above. If the tilted opening value is \(w\), the match probability is at most \(H(1+pw)\le H\). This completes the induction.

## Finite determination in principle

Use the [normalized money equations](unlimited.md) in fixed-player signs with multiplier \(r\) on losses, including passed doubles. For \(1\le r\le2\) the coordinate box \([-6,6]\) is invariant. Iteration from its top gives the greatest fixed point \(b_r\) there. Write \(G_r(x)\) for the price at the mandatory opening roll using normalized continuation \(x\). We have
\[
 r\le\rho \quad\Longleftrightarrow\quad
 \exists x\in[-6,6]^S\quad x=T_r(x),\quad G_r(x)\ge0.
\]
To see this, lift \(b_r\) by the actual stake in each finite personal-limit game. The disappearing offers belong only to \(B\), so this lift is a lower barrier, giving \(G_r(b_r)\le W_h(r)\). At a state after the opening, the first \(h\) turns from the centered cube are unaffected by the personal limit. Bounded-game values are at most six times stake, since an offer can be answered by passing. Finite backward induction from that upper barrier gives \(W_h(r)\le G_r(T_r^h(6))\). These bounds prove the equivalence by monotonicity and continuity. Ordinary expected winnings for arbitrary unrestricted strategies are unnecessary.

There are finitely many variables and gates. Fixing every max or min branch, and imposing the corresponding weak inequalities, gives a closed bounded polytope over the rationals in \(r\), the state prices and the gate values. Multiplication by \(r\) occurs only at explicit point awards. An exhaustive rational linear program over each of the finitely many branch patterns therefore yields a rational largest feasible ratio. This representation is very large. It also gives a separate type of witness for lower bounds on \(\rho\). A vector \(x\) in the box satisfying just \(x\le T_r(x)\) and \(G_r(x)\ge0\) is sufficient.

For a practical upper certificate it suffices to prove \(W_h(r)\le0\) at a single limit. One may alternatively bound \(G_r(T_r^h(6))\). The paired-comparison threshold already holds without solving either problem.

## Lean verification

* [Auxiliary bounded games](../DoubleSix/TiltGame.lean), [tests and critical ratio](../DoubleSix/TiltAxis.lean).
* [The extra offer](../DoubleSix/TiltRights.lean) and [the lower bound](../DoubleSix/TiltLower.lean).
* [Common and personal caps](../DoubleSix/TiltBridge.lean), [the one-game upper comparison](../DoubleSix/TiltLift.lean), [the interior induction](../DoubleSix/TiltOdds.lean) and [all scores](../DoubleSix/TiltUpper.lean).
* [Contradiction on a rational ray](../DoubleSix/TiltThreshold.lean) and [the phase theorem](../DoubleSix/TiltPhase.lean).

The [kernel run](../benchmarks/tilt-phase.txt) includes theorem dependencies. Run `lake build DoubleSix.TiltPhase`. In particular `Tilt.quadratic` proves \(\rho<11/10\) and \(176\rho-40\rho^2-145\le0\). [TiltStrict](../DoubleSix/TiltStrict.lean) excludes equality by proving that no rational has square six. The elementary quadratic formula gives the strict upper bound in item 3. The direct machine-checked decimal implication is \(\rho<109773/100000\).


### Rationality by a perturbation

For a separate proof in Lean, fix a rational-linear projection \(P:\mathbb R\to\mathbb Q\subset\mathbb R\) which fixes every rational. Such projections exist by linear algebra and need not be computable. Simultaneously replace the multiplier and every coordinate of a feasible vector by
\[
             z(t)=z+t(Pz-z).
\]
There is an open neighborhood of zero on which every strict gate comparison retains its sign. Equal real numbers have identical perturbations. Every rational multiplier, sum and ordered choice therefore produces exactly the perturbation of its original result in this neighborhood. This argument works for losses \(-rj\) because \(j\) is rational. There are only finitely many states and comparisons.

At \(r=\rho\) feasibility persists on both sides of zero, so \(r(t)\le r\) for positive and negative sufficiently small \(t\). The slope must vanish and \(r=Pr\). At fixed rational \(r\), the same argument at the greatest fixed point, using the upper barrier 6, shows that each coordinate is rational. In particular there exists a rational certificate of feasibility at the exact endpoint. A feasible table alone certifies a lower bound. Proving it is the largest feasible ratio requires an upper argument too.

* [Normalized game](../DoubleSix/TiltUnit.lean) and [bounded fixed point](../DoubleSix/TiltBox.lean).
* [Stake scaling](../DoubleSix/TiltTransport.lean), [personal-limit inequalities](../DoubleSix/TiltLimits.lean), [opening limit and finite tests](../DoubleSix/TiltTests.lean).
* [Perturbation of every gate](../DoubleSix/TiltSegment.lean), [rational threshold and state table](../DoubleSix/TiltRational.lean) and [strict comparison](../DoubleSix/TiltStrict.lean).
* [Kernel run](../benchmarks/tilt-rational.txt). Build with `lake build DoubleSix.TiltStrict`.
