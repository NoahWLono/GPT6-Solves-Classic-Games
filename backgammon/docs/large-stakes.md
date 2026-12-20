# Large payouts and the two limits of ordinary caps

A successful charged sweep does three different jobs. It identifies a [safe strategy](attainment.md), bounds its large payments, and controls how fast the two ordinary cap subsequences approach their limits. The last two estimates below depend only on a finite certificate. They avoid the worst-case waiting time for fifteen checkers.

Use the signed units of the player whose guarantee is being computed, so F maximizes at that player's decisions. Let a be the least fixed point, N the first successful stop used by the [solver](pivot.md), \(v=v_N\), \(d=2^{-N}\). The proofs use
\[
 -4\le v\le F^N(-4)\le a\le 3,\qquad Fv\ge v+d,
\]
and the strict [guard inequalities](sweep.md). Write \(D=a-v\), so \(d\le D\le7\). All results cover either player, ordinary and Jacoby play, and every standard live unlocked pre-roll board and right. Scale currency by the actual initial stake.

## Absolute payouts at high stakes

Let J be the number of additional accepted doubles before termination. Write M for the absolute award in final stake units, normally 1, 2 or 3. For **the certified controller** and every opponent, including an adaptive randomized opponent, put
\[
 q=2+d/7,\qquad K=2q(3q^N)/d.
\]
Then
\[
 \mathbb E[M q^J]\le7K,\qquad
 \mathbb E[M2^J\,{\bf1}_{J\ge k}]\le 7K(2/q)^k.
\]
Thus for \(p=\log_2 q>1\) even the p-th ordinary absolute moment is bounded by \(3^{p-1}7K\), since \(M^p\le3^{p-1}M\). Increasing k gives a uniform error bound for dropping those outcomes. Changing the rules at a cap can also change the earlier decisions. The first bound alone does not estimate that effect.

**Proof.** Charge a multiplier q at every take and absolute terminal amount M. A reserve with m slots needs at most \(3q^m\). One turn has at most one take, and the actor at zero rolls without offering and passes any offer. At the start of a turn in monitoring mode budget \(KD(s)\). In a subtree T let b be 1 if a take is still possible on a path and 0 if none can occur, allowing an overestimate. The conditional bill for payment or next budget is at most
\[
       (q/2)^b K(T(a)-T(v)) + q^b 3q^N .
\]
At our own choice a maximum at v suffices. At an opposing choice staying optimal at a, the gap in the chosen branch is bounded by the parent's gap. A strict departure switches to the reserve with N+1 slots including this turn, so the second term covers it. Chance mixes both components. A raise multiplies both by q, whereas tree prices already multiply by two. This explains the ratio q/2.

At the root, \(a-Fv\le D-d\) and \(a-Fv\le7\), giving
\[
 (q/2)(a-Fv)\le D-d/2.
\]
The remaining \(Kd/2\) pays the reserve term. Induct on the horizon then use monotone convergence on absolute payouts. On paths above threshold, \(2^J\le(2/q)^k q^J\). The [actual Lean threshold recursion](../DoubleSix/CashLarge.lean) also proves this last comparison directly, lowering k on each take until it reaches zero.

[One-take rule and reserve](../DoubleSix/CashTake.lean) · [monitor](../DoubleSix/CashMonitor.lean) · [moment](../DoubleSix/CashStake.lean) · [monotone limits](../DoubleSix/CashMeasure.lean) · [full application and rational bounds](../DoubleSix/CashMoment.lean). The power conversion with real logarithms is a mathematical corollary of the kernel-checked weighted bound. The latter is the form computed in the project.

## Effective cap approximation

For a pre-roll position with an owned cube let n be the number of remaining permissible takes. Let i be the player who would own after n more takes, including the current owner when n is even. Use i's guarantee, guard and signs. If C is the common-cap price in those signs, then
\[
       0\le a-C \le 7(1-d/7)^{\max(n-N,0)} .
\]
This also holds for the corresponding personal cap on player i even from the center using the exponent convention in [Personal](../DoubleSix/Personal.lean). The common centered game needs its own comparison because either player might make the first offer. At an owned state with a gap, the ordinary cap prices have two distinct limits, and the displayed bounds approach their respective endpoints separately.

**Proof.** The guard ensures every binary comparison has a common optimal branch at a and v. Induction gives exact linearity on the line segment for the whole turn tree and all its children. With \(r=1-d/7\) and \(0\le t\le1\),
\[
 F(a-tD)=a-t(a-Fv)\ge a-trD.
\]
Since \(F^N(-4)\ge v\), monotonicity gives \(F^{N+m}(-4)\ge a-r^mD\). The cap supplies at least n turns before any offer limitation could matter. The [finite barriers](../DoubleSix/Personal.lean) imply \(F^n(-4)\le C\le a\). Finally use [ownership parity](cap-parity.md). At a gap this convergence result cannot be strengthened to a common limit, as the [reachable four-board game](reduced-cash.md) illustrates.

[Segment and iteration proof](../DoubleSix/CashLine.lean) · [full cap statement](../DoubleSix/CashCapSpeed.lean). For standard fifteen-checker backgammon the stopping indices are not numerically known. These are computable but potentially very loose bounds and make no guess about convergence of the combined sequence.

```sh
LEAN_NUM_THREADS=1 lake build DoubleSix.CashMoment DoubleSix.CashCapSpeed
```
