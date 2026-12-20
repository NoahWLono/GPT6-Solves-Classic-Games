# Testing a geometric bound with one standard game

The [long-match rate theorem](rate.md) shows these tests recover the exact exponential rate when optimized together.

The subject here is the fresh fifteen-checker opening at any pair of distances \(n,m\), with sufficient cube cap. Write \(F(n,m)\) for its match-winning probability before Crawford. [All sufficient positive caps agree](concatenation.md).

For \(A>1\) and \(0<L\le1\), pay player zero \(A^j\) on winning \(j\) points and \(L^j\) on losing \(j\) points in **one** game. Player one minimizes this price, which is always positive. Use ordinary scoring with no Jacoby or beavers. In particular a pass pays for the current stake with the correct winner. All board decisions, opening rolls and cube responses are unchanged.

Let \(J_h(A,L)\) be the opening price with personal limits. If the current cube exponent is \(d\), zero can offer only at \(d<h+1\), one only at \(d<h\). Both are subject to the usual rights. Call \((A,L)\) admissible if \(J_h(A,L)\le1\) for at least one nonnegative integer \(h\).

**Theorem.** Every admissible pair gives the score-independent bound
\[
      F(n,m) A^n L^m\le2\qquad(n\ge0,\ m\ge1).
\]
Every admissible pair satisfies \(\rho(A-1)\le1-L\), with the [critical ratio](frontier.md) \(\rho\). If \(t\) is the [post-Crawford root](series.md), then \(A<t\), and conversely for every \(1<A<t\) the pair \((A,1-A/t)\) is admissible. This projection onto the win base does not determine all permissible loss bases.

All four assertions are about standard backgammon. The auxiliary game has bounded prizes even though its limits are allowed to be arbitrarily large. No statement about the expectation of an arbitrary uncapped money strategy is needed. For rational \(A,L\) and specified \(h\), a finite rational game suffices, far beyond practical whole-board evaluation.

## A single finite table for both directions

Write \(p_b\) for the cubeless probability of a win by zero at board \(b\), with player one on roll. For every \(A_0>1\), choose \(h\ge1\) so that
\[
 A_0^{2^h}\ge2,\qquad A_0^{2^h} p_b\ge2\quad\text{whenever }p_b>0.
\]
The same \(h\) works for all \(A\ge A_0,\ 0\le L\le1\). It exists because there are finitely many boards. The proof uses no numerical evaluation of the \(p_b\).

Allow player one two additional exponents for offers, \(h\) and \(h+1\), leaving zero's limit unchanged. The opening price stays **exactly** \(J_h(A,L)\). Here is a direct fixed-point proof. Use the common ambient cap \(h+2\), including states beyond those reachable from the opening. Hold the original table fixed. At an additional offer by one at stake \(s\), the cube already belongs to one. Let \(x\) be the original rolling value, \(y\) the rolling value at stake \(2s\) after an acceptance, still using the original table. Then
\[
 A^s p_b \le x \le A^{3s} p_b+L^s,\qquad 2x\le y+2.
\]
The first two inequalities compare with a frozen cube paying one on wins, zero on losses. In the original game neither side can offer at this cube. For the third inequality compare a win of factor \(f\) via \(2A^{sf}\le A^{2sf}\), and a loss via \(2L^{sf}\le L^{2sf}+2\). At the doubled stake zero alone has potential offer rights and can always roll. The affine comparisons pass through checker optimization, chances and cycles by bounded stopping.

If \(p_b\le0\), the pass price \(L^s\) already covers \(x\). Otherwise \(x\ge2\), so \(y\ge x\). The new minimizing option \(\max(L^s,y)\) therefore leaves \(x\) unchanged. All other Bellman equations are identical. Uniqueness for the bounded game proves equality. [Finite threshold](../DoubleSix/Exponential.lean), [price inequalities](../DoubleSix/ExpLarge.lean), [fixed point and opening](../DoubleSix/ExpExtend.lean).

Put \(D=3\cdot2^{h+2}\). The following rules convert local score bounds into an opening comparison. Fix \(C\ge0,\ n,m>1\). For each \(1\le j\le D\) use the same direction of inequality in both lines
\[
 F(n-j,m)\ \square\ C A^j,\qquad F(n,m-j)\ \square\ C L^j.
\]

* With \(\square\) equal to \(\le\) and \(m\ge2^h\), we have \(F(n,m)\le C J_h(A,L)\). This part works at **every** \(h\).
* With \(\square\) equal to \(\ge\), \(n\ge2^{h+1}\) and the large-cube condition above, we have \(F(n,m)\ge C J_h(A,L)\).

For the upper comparison match all offers by zero in the match and by one in the auxiliary game. The latter can be made in the match because the opponent needs at least \(2^h\). At matched cubes zero can never need an offer beyond its limit. The only way to reach exponent \(h+1\) is on zero's own offer, giving ownership to one. For the lower comparison use the extended game. Now match all offers by zero in the auxiliary game and by one in the match. At exponent \(h+2\) only zero could own by this construction. These invariant pairs of cubes prove that the listed prizes suffice. [Cube histories](../DoubleSix/ExpCouple.lean), [local result](../DoubleSix/ExpLocal.lean), [arbitrary sufficient caps](../DoubleSix/ExpScore.lean).

## The one-away edge

Write \(H_A=H((A^j)_j)\) for the post-Crawford operator. Then \(J_0(A,L)\le H_A+L\), since the two games have identical rights and loss prices differ by at most \(L\). For \(1<A<t\), \(H_A\le A/t\) by homogeneity, order and \(H_t=1\). Thus \(J_0(A,1-A/t)\le1\).

In the other direction put \(d=L^D/A\) for a positive loss base. Then
\[
            J_h(A,L)\ \ge\ (1-d)H_A+dA.
\]
In the comparison with post-Crawford play, accept extra doubles by one. Maintain only that the physical stake is at least the post-Crawford stake. When already at a two cube or higher, an unmatched simulated unit offer can be bounded by taking it and rolling in the exponential game. On every win \(z=A^j\ge A\), so \((1-d)z+dA\le z\). The price of any loss is at least \(L^D=dA\). This proves the comparison and shows that \(H_A\ge1\) is impossible if \(J_h\le1\). [Boundary comparison](../DoubleSix/ExpPost.lean).

## Passing from a local to a global estimate

Use induction on \(n+m\) to prove \(F(n,m)A^nL^m\le C_0\) for some fixed \(C_0\). At interior scores apply the upper comparison with \(C=C_0/(A^n L^m)\). A win beyond the target only improves the price comparison. A loss ending the match has probability zero of subsequent success.

For \(L_0=1-A/t\) take \(h=0\) and \(C_0=A\). When \(m=1\), Crawford gives no more than the post-Crawford price \(P_n\le t^{-n}\). When \(n\le1\), use \(F\le1\). This supplies all edge cases. For a general successful test at \(h\), take \(C_0=A/L_0^{2^h}\). The first estimate handles all \(m\le2^h\). [Induction](../DoubleSix/ExpUniform.lean).

Finally [concatenation](concatenation.md) gives \(F(dn,dm)\ge(F(n,m)/2)^d\) for \(d\ge0\). If \(F(n,m)A^n L^m>2\), the resulting powers violate the fixed bound \(C_0\). This removes its dependence on the pair and on the limit. The necessary inequality follows from the [diagonal obstruction](critical-band.md). [Lean result](../DoubleSix/ExpBound.lean).

## Reproduction

```sh
LEAN_NUM_THREADS=1 lake build DoubleSix.ExpBound
```

The [component logs](../benchmarks/exponential.txt) record kernel results and resource use. No numerical full-board execution of the one-game price is claimed.

## Stabilization

There is a single finite test for each pair. For all integers \(k\ge h\),
\[
 J_k(A,L)\le J_h(A,L).
\]
Track the cubes through the larger game's maximizing offers and the smaller game's minimizing offers. At exponent \(h+1\) only one can own in a matched history, so the larger maximizing limit never matters. Here and above “one” means player one. Conversely match the maximizing offers in the **extended** game against the minimizing offers in the larger game. At exponent \(h+2\) only zero can own. This bounds the extended opening price by \(J_k(A,L)\).

When \(h\) satisfies the large-cube condition and \(0\le L\le 1\), extension preserves the opening price. Therefore \(J_k=J_h\) for every \(k\ge h\). In particular for a given \(A>1\), one sufficiently large \(h\) tests all positive loss prices at once. [Lean proof](../DoubleSix/ExpStable.lean).

## An explicit cutoff

No numerical cubeless table is needed for a worst-case bound. Take \(N=2\cdot 26^{30}\), counting ordered lists so that the proof need not assume permutation invariance. Then every positive cubeless probability of winning satisfies
\[
   p\ge 36^{-N}.
\]
Here the ordinary fixed-player probabilities include both choices of player on roll.

**Proof.** If a state has \(0<p\le z\) and \(36z<1\), there is a state with value in \((z,36z]\). Otherwise change all the probabilities at most \(z\) to zero. At an affected state the original optimal value after every roll was at most \(36z\), since all 36 contributions are nonnegative. At a maximizing roll every option is therefore sent to zero, and at a minimizing roll at least an optimal option is sent to zero. A terminal win would exceed \(36z\). At unchanged states monotonicity bounds the new update by the old value. Thus the changed vector is an upper bound on its own update. Bounded-game comparison makes it an upper bound on the true value, contradicting \(p>0\).

If \(36^N p<1\), apply this observation to \(z=36^i p\), \(0\le i<N\). The disjoint intervals supply \(N\) distinct states besides the original one. But encoding 30 individual checker locations from 0 through 25 and the player on roll gives at most \(N\) states. This proves the bound.

In the large-cube condition we may now simply choose \(h\ge1\) with \(A_0^{2^h}\ge 2\cdot36^N\). This is an explicit termination bound, much too large for practical exhaustive evaluation. It does not bound the resources needed to solve the resulting game by anything small. [No gap](../DoubleSix/ExpChance.lean), [counting argument](../DoubleSix/ExpCard.lean).
