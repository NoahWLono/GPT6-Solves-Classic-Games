# Algebraicity in every lattice direction

Let \(S\) denote the [standard match decay rate](rate.md), with 15 men per side, Crawford and post-Crawford, sufficient cube cap for each score, and a fresh opening.

**Theorem.** For all nonnegative integers \(n,m\), \(\exp(S(n,m))\) is a real algebraic number. When \(m>0\) and \(S(n,m)>0\), there exist \(A>1,\ 0<L\le1\) passing the [one-game test](moments.md) such that
\[
   e^{S(n,m)}=A^n L^m.
\]
For arbitrary nonnegative real \(x\) and positive real \(y\) with \(S(x,y)>0\), the supremum is likewise attained. The algebraicity assertion concerns integer directions.

This is an existence result. It does not supply the polynomial or a feasible way to enumerate its coefficients. The [rational bracket algorithm](rate-grid.md) and [numerical bounds](rate-numbers.md) serve separate purposes. In particular the proof does not assume an algebraic solution to an unbounded stochastic game.

## Removing the infinite disjunction

Write \(a=\log A, b=-\log L\). The finite-board test at permissions \(h\) pays \(A^j\) or \(L^j\) for a \(j\)-point win or loss to player zero. Its value \(J_h\) is continuous in the two bases. Indeed, if the finitely many prizes change by at most \(d\), translating all prizes by \(d\) dominates the new ones. Either direction of comparison bounds the new value within \(d\) of the old one. This applies to the entire cyclic game with the opening and cube.

Choose any passing bid with positive price \(z=ax-by\). Every bid doing at least as well satisfies
\[
  z/(x+1)\le a\le 1,\qquad 0\le b\le x/y.
\]
On this rectangle choose a threshold \(h\) large enough for the smallest possible win base. The stabilization theorem applies to every larger base too. Hence membership in the successful set throughout the rectangle is equivalent to one closed inequality \(J_h(e^a,e^{-b})\le1\). The continuous linear objective attains its maximum on that nonempty compact set.

At \(y=0\) this argument would lose its upper bound on \(b\). There the separate axis identity gives \(e^{S(n,0)}=t^n\) for the post-Crawford root \(t\). For a zero rate the base is one.

## A finite transfer proof

A real-closed-field elimination argument would also give algebraicity once a finite test suffices. The Lean proof instead uses a near-identity embedding and transfers the **original solved Bellman equations** to real games on a common set of indices. This avoids implementing general quantifier elimination.

1. If \(w\) were transcendental over \(\mathbb Q\), first send \(w\) to \(w+\epsilon\) in a fixed ultrapower of the reals, for a positive infinitesimal \(\epsilon\). Extend from polynomial evaluations to fractions. Nonzero denominators remain nonzero because the standard part agrees.
2. Take a maximal partial graph by chain union and Zorn's lemma. If a missing real is transcendental over the domain, adjoin it with its ordinary image. Otherwise take a least-degree polynomial vanishing there. Characteristic zero ensures a simple root. The polynomial divides every other relation. Two real endpoints isolate this root with opposite signs. Transfer the signs to the changed coefficients and use the ordinary intermediate value theorem coordinate by coordinate. The resulting finite hyperreal root has the required standard part by isolation. Thus the maximal graph is defined on all reals.
3. Represent the image of each number by a sequence. Equalities, strict inequalities, minima, maxima, sums and products for a finite calculation all hold on a common set in the ultrafilter. For the game, take one equation per live board, turn and cube context. The game on each good index has that transformed table as a fixed point. Uniqueness identifies it with the true solved table. The same argument covers the 30 opening outcomes. No time truncation is involved.
4. If the maximal product \(A^nL^m\) were transcendental, perturb that single number upwards. On a common good index the product increases, the bases remain admissible, and the same finite test passes. This contradicts maximality. If the post-Crawford root or any positive integer power of it moved, the root equation would still hold, contradicting uniqueness.

The embedding also fixes every algebraic real exactly. Factor its simple polynomial root as \((X-x)q(X)\) with \(q(x)\ne0\). The image is a root of the same rational polynomial and \(q\) at the image still has nonzero standard part. Therefore the image equals the ordinary copy of \(x\).

## Proof index

* [Continuity](../DoubleSix/ExpContinuous.lean), [attainment](../DoubleSix/InfMaximum.lean), [integer directions](../DoubleSix/InfRate.lean).
* [Graphs](../DoubleSix/InfGraph.lean), [fractions](../DoubleSix/InfFractions.lean), [intermediate values](../DoubleSix/InfIntermediate.lean), [least degree](../DoubleSix/InfMinimal.lean), [root isolation](../DoubleSix/InfBracket.lean), [extension](../DoubleSix/InfEmbedding.lean).
* [Real representatives](../DoubleSix/InfShadow.lean), [transfer of the cyclic table](../DoubleSix/InfGame.lean), [transfer of prices](../DoubleSix/InfMoments.lean), [fixed elements](../DoubleSix/InfRigid.lean).

Use `lake build DoubleSix.InfRate DoubleSix.InfRigid`. The theorem `DoubleSix.MatchRate.algebraic_rate` needs only the usual three Lean foundational axioms for propositional extensionality, choice and quotients.

## Finitely many maximizing base pairs

Suppose \(x,y>0,\ S(x,y)>0\). Among all successful tests the set of maximizing pairs \((A,L)\) is nonempty and **finite**, even when \(x/y\) is irrational. If \(x,y\) are positive integers, **both coordinates of every maximizing pair are algebraic**. In that case the values of all pre-roll boards in each of their finite one-game tests are algebraic as well.

Here is why finiteness survives both cycles and arbitrary permissions. The rectangle argument supplies one \(h\) that works for all maximizers. At this \(h\), assign a label to each table of terminal prices and each proposed table of pre-roll values. The label records binary gate choices in every Bellman equation and the opening. Use a consistent convention at ties. In a common label every gate gives the arithmetic mean of its two output values when evaluated on the averaged input tables. This follows by induction on the finite expression, and works for both signs of comparisons.

Now label each **solved** table this way. Averaging two of them in a common label gives the exact solved table at the averaged terminal awards. Indeed it satisfies every equation and the solution is unique. The opening price is the corresponding average too. There are finitely many labels since the layer is finite. This existence proof never constructs the entire collection.

For two successful pairs \((A,L),(B,M)\) in a common label, each prize at the midpoint of the **bases** is at most the midpoint of the **prizes**, since every \(j\)-th power is convex on the positive axis. By monotonicity that midpoint of bases passes. But
\[
  x\log((A+B)/2)+y\log((L+M)/2)
   > \tfrac12\{x\log A+y\log L+x\log B+y\log M\}
\]
if at least one coordinate differs. Thus distinct maximizers require different labels. The proof makes no uniqueness assertion across labels.

When \(x=n,y=m\) are integers, a maximizing pair is characterized among the successful pairs by the polynomial equation \(A^n L^m=e^{S(n,m)}\). The right side has already been proved algebraic. Under the transfer above it stays fixed, so on a common set of indices the transformed pair is still maximizing. It must equal the original on that set after excluding finitely many other points using the standard parts of the coordinates. Since this works for every shift, each coordinate is algebraic. The argument for the entire pre-roll value table uses the same shifted Bellman equations with fixed prizes.

The Lean chain runs from [finite labels](../DoubleSix/Cell.lean) to [cyclic games](../DoubleSix/CellGame.lean), [prize comparisons](../DoubleSix/CellPrice.lean), [finiteness](../DoubleSix/CellFinite.lean) and [individual algebraicity](../DoubleSix/InfWinners.lean). Run `lake build DoubleSix.InfWinners`. The finite set can be extraordinarily large and the proof supplies no practical enumeration bound.
