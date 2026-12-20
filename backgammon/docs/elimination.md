# An exact algorithm for the critical ratio

The [critical-ratio theorem](frontier.md) reduces the long-match problem to a finite-dimensional question. This page describes an **executable Lean algorithm** for that question. It is an existence and correctness result for the standard board. The [small runs](../benchmarks/elimination.txt) below are the actual computations. No numerical evaluation of the full-board critical ratio is claimed.

## What the algorithm returns

Use a single scalar \(r\) and one unknown \(x_i\) per signed normalized pre-roll position, retaining both rollers and all three ownership labels. In [TiltProgram](../DoubleSix/TiltProgram.lean) each mandatory checker decision is compiled into a rational expression, with leaves for continuation values or terminal rewards. A terminal loss of \(j\) is the constant multiple \(-jr\). Cube responses, rolling and offering need only min, max, addition and multiplication by rational constants. At the opening use the average over the thirty ordered rolls with distinct dice and no cube decision.

Write \(T_r\) for the one-turn update and \(G_r\) for the opening. The single constraint used in [TiltSolve](../DoubleSix/TiltSolve.lean) is
\[
 \max\left\{1-r,\ r-2,\ -G_r(x),\ \max_i|x_i-T_r(x)_i|\right\}\le0
\]
with every variable bounded by 6 in absolute value. This is equivalent to the fixed-point feasibility statement in [TiltTests](../DoubleSix/TiltTests.lean). The input type of the program is a natural number with a proof it equals fifteen. This keeps the domain generator executable without constructing it during type checking. The program enumerates all legal lists even when different permutations denote the same board.

The theorem `DoubleSix.Tilt.Code.solves` proves all of the following for the program's outputs.

* The rational returned by `ratio` equals the critical ratio defined by the infinite family of personal-limit games.
* The rational `table` is in the six-unit box, satisfies the normalized equations at exactly that ratio, and has a nonnegative opening.
* The comparison is over **real** feasible vectors.

The maximizing table need not be the greatest fixed point. This optimizer is a separate proof of rationality from the projection argument. Neither proof presumes a unique fixed point or nonsingularity of a policy matrix.

## Projecting one real coordinate

Let \(f\) be an expression of the indicated kind. Require \(f\le0\) and choose one variable \(z\) for elimination. Form
\[
     g=\max(f,z-6,-6-z).
\]
Fix the other coordinates \(y\). The function \(t\mapsto g(y,z=t)\) is continuous. [Line enumeration](../DoubleSix/ElimLine.lean) produces a finite list of possible expressions \(a t+b(y)\) at a point. The slope \(a\) is rational. Constants and other variables have slope zero. At an addition take all pairs and add their slopes and intercepts. At a scale multiply both by the rational. At a min or max concatenate the lists. This only asserts that some listed expression gives the actual value at each point.

Suppose \(g\le0\) is feasible in this coordinate. The feasible set is closed, nonempty and bounded above. At its greatest member \(u\), **some nonconstant listed line vanishes**. To see this, suppose none does. For each line, one of the following holds in a neighborhood of \(u\).

* Its value is strictly negative.
* Its value at \(u\) is positive, so it remains strictly above the continuous expression there.
* It is identically zero.

The finite intersection of these neighborhoods contains points larger than \(u\) where the expression would have to be nonpositive. This is impossible. [Boundary proof](../DoubleSix/ElimEdge.lean). The argument permits isolated feasible points and flat portions of the sublevel set.

For each nonzero slope put \(w=-b(y)/a\). Substitute it for \(z\) throughout the **original guarded expression**, including every min and max. Take the minimum of the substituted expressions and the constant 1. The result is nonpositive exactly when an admissible \(z\) exists. The guards reject out-of-box proposals. The full substitution checks the actual branch, so spurious lines in the list cannot create a false solution.

[Projection and choice](../DoubleSix/ElimStep.lean) prove this equivalence and justify scanning the candidate list when the other coordinates are rational. The scan returns the greatest feasible candidate or the out-of-box sentinel \(-7\). [Reconstruction](../DoubleSix/ElimSolve.lean) removes all auxiliary coordinates, maximizes the remaining target and restores each eliminated coordinate in reverse order. Evaluating the original expression and all bounds at the resulting vector decides feasibility. The proof compares the computed vector with *any* real solution. There is no convergence parameter or iterative tolerance.

## Cost

With \(L\) syntax nodes and \(P\) possible lines, a single line list can have \(2^{O(L)}\) entries. For example, summing \(d\) binary choices can produce \(2^d\) lines. A single unshared intercept occupies \(O(L)\) syntax nodes. Substituting each proposal into a guarded tree therefore costs \(O(PL^2)\) syntax nodes in an unshared representation. This bound is per projection and ignores rational bit lengths. Repeated substitution can iterate the exponential bound. The solver is suitable for tiny verification examples and a formal computability result. It is a poor choice for a large random-access database. A branch-based linear programming implementation or specialized elimination of game components could change these costs.

## An alternating game with a jump

Consider a separate game. The roller wins one stake with probability \(1/4\). Otherwise the other player rolls. Use the ordinary cube and the tilted payment \(-r\) per lost point. At the opening choose the roller with equal probability and force the first roll. Use the first player's signs. Let \(x,y\) be the two roller-owned prices for the first and second players on roll respectively, \(a,b\) the corresponding opponent-owned prices, and \(c,d\) the centered prices. For a lower witness it suffices to require
\[
\begin{aligned}
 a&\le (1+3y)/4, & b&\le(-r+3x)/4,\\
 x&\le\max((1+3b)/4,\min(1,2a)),&
 y&\le\min((-r+3a)/4,\max(-r,2b)),\\
 c&\le\max((1+3d)/4,\min(1,2a)),&
 d&\le\min((-r+3c)/4,\max(-r,2b)).
\end{aligned}
\]
The opening is \((1-r+3(c+d))/8\).

If \(x\le1/7\), the inequalities give \(y,d\le-2/7\) and \(c\le1/14\), so the opening is at most \(-9/112\) for \(r\ge1\). Otherwise rolling alone cannot justify \(x\), so \(x\le2a\). Two bounds on \(y\) give
\[
    x\le \tfrac12+\tfrac32\min((3-4r)/7,-r/2+3x/2).
\]
[Actual kernel calculation](../DoubleSix/ElimToy.lean) maximizes \(r\) subject to this last necessary condition in the two-variable box. It returns \((r,x)=(18/17,4/17)\). At this endpoint insert
\[
    (x,y,a,b,c,d)=(4/17,-3/17,2/17,-3/34,4/17,-3/17).
\]
All six original equations hold with equality, and the opening is \(1/68\). Every larger \(r\) through 2 forces an opening of at most \(-9/112\). Thus this example's greatest normalized opening has a downward jump. [Lean witness and upper argument](../DoubleSix/Coin.lean). Continuity of each bounded personal-limit game cannot justify continuity of the limiting upper price in general. The example makes no numerical prediction for the standard board.

## Replay

```sh
LEAN_NUM_THREADS=1 lake build DoubleSix.TiltSolve DoubleSix.Coin
lake env lean DoubleSix/ElimToy.lean
```

The [test log](../benchmarks/elimination.txt) records the toy maximum, an isolated right endpoint \(3/2\), a plateau ending at 2 and rejection of \(1+|x|\le0\). Each computation also has a kernel decision proof.
