# Reconstructing all money rights from ordinary centered prices

**Standard fifteen-checker theorem.** For ordinary scoring the real solutions of the normalized unlimited-cube equations are in order-preserving bijection with the fixed points of a single centered operator. The restriction and its inverse preserve sup distance exactly. Two bounded stopping calculations recover both owned fields from the ordinary center. One more recovers the Jacoby center.

There is also a test using **only centered common-cap games**. All centered ordinary sequences converge, on every legal live unlocked board and for either named roller, if and only if the whole unlimited game has one real normalized solution. This is equivalent to existence of a [saddle defined against all unilateral deviations](attainment.md) in every phase for either scoring rule. The theorem does not establish which side of that equivalence holds for the standard board.

## Fixed point reconstruction

Measure money in current stakes from the perspective of player 0. A coordinate s now consists of a board and the identity p of the roller. Let R denote ordinary checker play with the existing cube right held constant through the roll, including terminal scoring. R maximizes for player 0 and minimizes for player 1. Let \(E_0=\max,\ E_1=\min\). A complete solution has centered values z and values \(U_i\) when player i owns. The normalized price just after taking an offer from p is \(y(s)=U_{1-p}(s)\), since p must now roll. Let
\[
        h(s)=E_{1-p}\big((-1)^p,\,2y(s)\big).
\]
It is the value of an offer including the opponent's response at the unraised stake. Ownership before a legal offer disappears from this expression.

Given a table g, let \(V_i(g)\) be the bounded stopping game in which the roller can settle for g(s) when p=i. Otherwise rolling is compulsory. In notation,
\[
      V_i(g)(s)=
       \begin{cases} E_i(RV_i(g)(s),g(s)) & p=i,\\
                     RV_i(g)(s) &p\ne i.
       \end{cases}
\]
The uniform checker termination bound applies, hence the solution is unique. The ordinary equations give \(U_i=V_i(h)\) and \(z(s)=E_p(Rz(s),h(s))\).

**Settlement identity.** \(U_i=V_i(z)\). Giving only player 0 the settlement option can only improve player 0's result relative to giving it to both. Likewise for player 1. Formally z is a lower barrier for \(V_0(h)\) and an upper barrier for \(V_1(h)\). Thus \(U_1\le z\le U_0\). At p=0 we have \(h\le z\le U_0\), so replacing h by z in the maximum that defines \(U_0\) leaves the maximum unchanged. At p=1 the reversed inequalities work in the minimum for \(U_1\). Uniqueness of each bounded game proves the claim.

[Owned equations](../DoubleSix/CenterOwned.lean) · [settlement proof](../DoubleSix/CenterRecover.lean). Settlement is a device for **pricing**. Actual actions must be reconstructed from the original roll, offer and response trees, including their [guard](sweep.md) where needed.

Define \(B_j(y)\) as the centered game terminating on an offer at h computed from y. Only pre-offer checker awards use the Jacoby flag j. Let \(X(z)\) be the triple \((z,V_0(z),V_1(z))\) and \(Y(x)(s)=x_{1-p}(s)\) the owned price after a take. The reduced ordinary equation is
\[
                 z=B_{\rm ordinary}\big(Y(X(z))\big).
\]
The settlement identity gives one direction. Conversely if z satisfies this equation, the same identity applied to the resulting h gives \(V_i(z)=V_i(h)\). Hence \(X(z)\) satisfies all original equations. [CenterLift.solutions](../DoubleSix/CenterLift.lean) implements the bijection.

Each bounded game is monotone in its settlement rewards. Moving them by at most e moves its price by at most e. Indeed, shifting the entire old solution up and down by e supplies barriers, since every checker average is nonexpansive. Thus \(X\) is nonexpansive, and its center is exactly the input z. In particular
\[
   \lVert x-x'\rVert_\infty
       =\lVert x_{\rm center}-x'_{\rm center}\rVert_\infty
\]
for any two ordinary full solutions. **The largest security gap is attained at some ordinary centered state.** The reduced operator is monotone and 2-Lipschitz. That constant does not imply contraction. [CenterMetric](../DoubleSix/CenterMetric.lean).

Changing the scoring convention replaces the center by \(B_j(Y(x))\), leaving both owned fields intact. The same construction in reverse returns the original solution, and both directions preserve order. It follows that the least and greatest solutions also correspond. [CenterBoth.regenerate](../DoubleSix/CenterBoth.lean).

## Centered cap parity and a uniqueness test

Use a common stake cap \(2^{n+1}\). If the first offer is taken there are n further takes available. The player who would ultimately own at the cap is the responder for even n and the offerer for odd n. In fixed player-0 signs let a,b be the unrestricted least and greatest solutions. Construct two take tables by selecting a at an owned state when the final owner would be 0, and b when that owner would be 1. The parity and the **current roller** both enter the selection. In particular neither table generally uses just a or just b.

Apply \(B_j\) to these selected take values. The resulting centered tables are the two limits. More precisely, [CenterFinite](../DoubleSix/CenterFinite.lean) reduces the actual finite cap to this bounded game with the finite post-take prices. If \(e_i(n)\) is the [owned cap error](large-stakes.md) for final owner i, the error from the parity limit is at most \(2\max(e_0(n),e_1(n))\) uniformly over boards. The first accepted double accounts for the two. No waiting-time constant appears. [Rate proof](../DoubleSix/CenterRate.lean) · [subsequence convergence](../DoubleSix/CenterLimits.lean).

Suppose the centered limits agree **on all boards and both named rollers**. Insert this common continuation into the centered equations. At each state one parity used the a continuation on a take and the other b. The equality of the pre-offer tables implies that the common continuation solves both equations obtained by using only a or only b on takes. Uniqueness of each bounded game forces \(a_{\rm center}=b_{\rm center}\). For ordinary scoring the settlement identity gives \(a=b\) everywhere. Conversely if the full solution is unique, personal caps squeeze the centered sequence to its price. The [Lean criterion](../DoubleSix/CenterTest.lean) combines this with [attainment](attainment.md) for every phase, and transfers uniqueness between ordinary and Jacoby play. The quantifier over all centered boards matters. Convergence at a single centered board need not test every descendant.

## Lossless experiment with four and eight points

Apply the same decomposition to the [two small checker games](reduced-cash.md). A compressed `DSZ1 h n D` header records the quadrant size, guard index and joint positive denominator. Each row in lexicographic board order stores the ordinary centered lower numerator and, only when positive, the difference to the upper numerator. The other roller designation follows by negation and interchange of endpoints. The decoder recomputes the stopping weights, then both owner games and the Jacoby center. It has no access to any other price file.

| Points | Full text, bytes | Center only, bytes | Rows with second numeral | Decoded signed fields | Byte comparison |
|---|---:|---:|---:|---:|---|
| 4 | 53,892 | 6,846 | 19 | 2,096 | identical |
| 8 | 4,422,279 | 549,598 | 0 | 17,152 | identical |

The measured ratios include removal of repeated coordinates and weights. They do not establish a universal storage ratio or computational speedup. The joint denominator can be larger than one for just the center.

**Integer iteration.** For a bounded auxiliary game with monotone operator T and exact solution \(a/D\), start from a lower barrier x in integer units. Update one or more coordinates toward
\[
                          A(x)=\lceil D\,T(x/D)\rceil .
\]
The invariant is \(x\le a,\ x\le A(x)\). Upward rounding preserves the first inequality **because a is integral**, and monotonicity preserves the second. When no coordinate can advance, \(T(x/D)\le x/D\), so the unique real solution lies below x/D. Therefore x=a. The integer potential \(\sum_s(a_s-x_s)\) decreases on each strict update. [CenterGrid](../DoubleSix/CenterGrid.lean) verifies the invariant, strict decrease, finite synchronous bound and applicability to bounded backgammon arenas. This proof needs exact representability. A proposed grid is never accepted on a rounded residual alone.

The [decoder](../src/center_codec.py) starts at −3D and keeps a queue of rows whose successors changed. It rejects any stationary result that fails its unrounded equations. The [full independent verifier](../src/check_reduced_cash.py) then evaluates every legal choice and both charged guards on the expanded file. This last check is required because a maliciously supplied center column need not be a valid fixed point. The Python parser, graph and queue are outside the kernel proof.

```sh
make center-codec
LEAN_NUM_THREADS=1 lake build DoubleSix.CenterBoth DoubleSix.CenterGrid
```

[Four-point data](../certs/center1.txt) · [eight-point data](../certs/center2.txt) · [round trips](../benchmarks/center-codec.txt) · [independent audits and malformed inputs](../benchmarks/center-codec-check.txt). The larger expansion needed 13,456,221 visits to individual rows and used under 17 MiB peak memory in the measured decoder run.
