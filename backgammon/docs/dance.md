# Exact cube decisions at symmetric bar positions

Take standard fifteen-checker backgammon with an unrestricted money cube, ordinary or Jacoby scoring. Stakes are in units of the current cube. The criterion is the [best guarantee against arbitrary unilateral deviations](attainment.md), requiring a finite absolute expectation against every opponent.

Both players have a checker on the bar. Their remaining pieces form the same multiset in their own coordinates, including men off and on the bar. Each has made exactly five of the six home points. Any one of the six points can be open. The checker lists need not occur in the same order.

* **Roll with the owned cube.** Giving up the immediate opportunity to redouble leaves the roller's optimal guarantee intact. Either named player can do this on every such board. [Physical-board theorem](../DoubleSix/DancePhysical.lean).
* **Take if both players have borne off at least one checker.** This applies both to a first offer and to a redouble. The responder's best guarantee improves over passing by at least \(39/61\) of the stake before the offer. [Reply theorem](../DoubleSix/DanceTake.lean).
* **Price the passes in closed form.** The formulas below recover all six extremal prices from the conditional checker prices on the eleven ordered rolls that can enter. They include an exact criterion for having a saddle at either owned right. [Lean enclosure proof](../DoubleSix/DanceBox.lean) and [rational evaluator](../src/dance.py).

These are initial decisions. After the roll or acceptance use an optimal security policy from that phase. Arbitrary substitutions on every revisit can affect integrability. The first result concerns an owned cube. It does not prescribe whether to offer a centered cube.

## Coverage

The [static census](../benchmarks/dance/census.txt) counts physical boards in roller-relative coordinates. No doubling context is counted twice. A necessary condition for a position with both players on the bar to be reachable is that a checker remain on one player's points 19 through 24. This follows from the [last nonempty turn](../DoubleSix/BarBoundary.lean).

| Off on each side | Per open point | All six choices | Pass the necessary condition |
|---:|---:|---:|---:|
| 0 | 7,222 | 43,332 | 7,296 |
| 1 | 1,381 | 8,286 | 1,104 |
| 2 | 202 | 1,212 | 114 |
| 3 | 20 | 120 | 6 |
| 4 | 1 | 6 | 0 |
| Total | 8,826 | 52,956 | 8,520 |

There are 9,624 static boards in the strict-take result. The necessary condition leaves 1,224 of them. Full reachability within the table is unknown. Two [verified prefixes](obstruction.md) reach zero-off examples.

The [enumeration](../scripts/dance_census.py) fixes one bar checker and five pairs. It places the four unassigned checkers, including possible off men. It tests every placement for consistency and verifies the set of legal entry dice. An independent count uses \(z\) for a remaining man. With \(r\) off and a fixed open point, take the coefficient of \(z^{4-r}\) in

\[
 \frac{(1+z)^6}{(1-z)^{12}}\left(1+z+\frac{z}{1-z}\right).
\]

Five already made points and the bar accept arbitrary extra checkers. Each of six complementary pairs from 7 through 18 must have at least one point empty. At the open point there can be a lone blot, or any positive number on its complement, or neither. Only \(z/(1-z)\) in the last factor qualifies for the necessary reachability condition.


## The six prices

Use the roller's sign. A superscript minus denotes the roller's best guarantee. A plus denotes the negative of the other player's best guarantee. Thus minus is always at most plus. Write \(A,B,C\) for prices at the opponent-owned, roller-owned and centered cube. On each of the eleven successful entry rolls, optimize checker play using the indicated extremal continuation and then average over the eleven, obtaining respectively \(m^\pm,n^\pm,c^\pm\). Include all checker decisions after entering. These quantities are still unknown in general.

Define
\[
 d(a,b)=\frac{36a-25b}{61},\qquad
 t(a,b)=\frac{11a-25b}{36},\qquad q(x)=\min(1,2x).
\]
The exact [owned prices](../DoubleSix/DanceWait.lean) are
\[
 \begin{aligned}
 B^-&=d(n^-,m^+), & A^+&=d(m^+,n^-),\\
 B^+&=\max(d(n^+,m^-),q(A^+)), & A^-&=t(m^-,B^+).
 \end{aligned}
\]

For the [centered price](../DoubleSix/DanceCenter.lean), let \(u^\pm=q(A^\pm)\). In either scoring convention,
\[
 C^\pm=\max(u^\pm,\min(d(c^\pm,c^\mp),t(c^\pm,u^\mp))).
\]
These formulas are evaluated once, in order. No search through an unbounded series of accepted redoubles at the board is necessary. The entry prices can depend indirectly on this board through other contact cycles.

A [componentwise enclosure](../DoubleSix/DanceBox.lean) of the six inputs suffices. Use lower bounds for minus inputs and upper bounds for plus inputs. The resulting minus prices are lower bounds and the plus prices upper bounds. This follows by monotonicity with these signs. The [separation test](../DoubleSix/DanceTest.lean) below uses bounds in the other direction.

## Why these roots are selected

Fix player names. Exchanging the names negates the prices and exchanges the two extrema, by [order reversal](../DoubleSix/DanceSides.lean). Consequently every forced pass contributes the negative opposite bound in roller signs. The [roll decomposition](../DoubleSix/Dance.lean) and [one-variable reduction](../DoubleSix/DanceLocal.lean) give
\[
 A^\pm=t(m^\pm,B^\mp),\quad
 B^\pm=\max(t(n^\pm,A^\mp),q(A^\pm))
      =\max(d(n^\pm,m^\mp),q(A^\pm)).
\]
For the last equality, \(t(n,t(m,x))\) is affine of slope \(625/1296<1\), with fixed point \(d(n,m)\). The other branch is held fixed in this calculation. The centered equation is \(C^\pm=\max(t(c^\pm,C^\mp),u^\pm)\). Substituting once and checking which maximum binds gives the centered formula.

The two owned equations still couple through \(q\), where the effective slope magnitude can be \(25/18>1\). Solving just the simultaneous equalities could choose a different root. To select the actual extrema put \(M=m^+\), \(n=n^-\), \(l=d(n,M)\), \(L=\max(l,(11M-18)/25)\), \(H=(11M-25L)/18\). Thus \(H=q(t(M,l))\). We prove \(B^+\ge H\).

If \(H<L\) then \(H\ge1\) is impossible since \(L=(11M-18)/25\) when the cap is active, which is at most \(3/5\) as \(M\le3\). In the uncapped case \(H<l\le B^-\le B^+\). If \(H\ge L\), take the greatest fixed vector in player 0 signs. Increase by a pointwise maximum just three entries at the board, to at least \(H\) for player 0 owning and rolling, \(-L\) for player 1 owning and rolling, and \(H/2\) for player 0 rolling with player 1 owning. The resulting vector is still at most 3.

All other entries retain their lower inequalities by monotonicity. At the three modified entries the eleven exit contributions cannot fall. The identities and inequalities
\[
 18H+25L=11M,\quad 11n-25H/2\le36L,\quad
 -m^-\ge-M,\quad L\le H\le1
\]
give \(y\le F(y)\) for the raised vector. [Lean checks every branch](../DoubleSix/DanceShift.lean). Iterating from 3 bounds every such vector from above. Therefore the greatest fixed vector already meets the three targets. As \(B^-\ge l\), the formula for \(B^+\) follows.

For the crucial lower price, put \(X=B^+\), \(Y=B^-\). Comparing each extremum with the same cubeless value gives \(t(M,Y)=A^+\le Y\). Suppose \(Y>l\). Then \(18Y+25X\le11m^-\le11M\). If \(X\ge1\), this contradicts \(61Y\ge11M\) and \(M\le3\). If \(X<1\), the newly proved bound \(X\ge H\) gives \(18X+25l\ge11M\), impossible since \(X\ge Y>l\). Thus \(Y=l\), and \(t(n^-,A^+)=Y\). By the phase guarantee theorem, committing to a roll attains precisely the optimal guarantee. [Checker permutation invariance](../DoubleSix/DancePhysical.lean) removes the equal-list convention used in the calculation.


## A reply and the size of the gap

After a legal offer the responder can pass for \(-1\) or take for a best guaranteed \(-2A^+\). Once the opponent of player 0 has a man off, the normalized player 0 price is at most 1. For [the comparison proof](../DoubleSix/DanceSingle.lean) replace it by 1 on that closed set. Any violating price must be supported by a roll, since the offer is bounded by 1 or controlled by player 1. Cut the bounded rolling game at the nonviolations. A hit never returns an off man, so the new vector is an upper barrier. This also bounds \(M\) by 1 at the symmetric position. Since \(A^+\le B^-\), the formulas give \(M\le n^-\) and \(A^+\le11/61\). Thus accepting gives at least \(-22/61\), strictly better than passing.

For \(g=B^+-B^-\), [exact elimination](../DoubleSix/DanceCriterion.lean) yields
\[
 61g=\max\{25(m^+-m^-)+36(n^+-n^-),\
       \min(61+25m^+-36n^-,\,97m^+-86n^-)\}.
\]
At either owned right a saddle exists **if and only if**
\[
 m^+=m^-, \qquad n^+=n^-, \qquad 97m^+\le86n^- .
\]
A redouble by the roller can tie a roll precisely when the first two equalities hold and the last inequality is an equality. The [loss of guarantee from redoubling](../DoubleSix/DanceDecision.lean) is at least \(\min(7g/18,53/549)\).

Given a lower bound \(m_0\le m^+\) and upper bound \(n^-\le n_0\), the [three-entry comparison](../DoubleSix/DanceGap.lean) proves
\[
 g\ \ge\ \min\left(\frac{97m_0-86n_0}{61},\frac25\right).
\]
The same lower bound holds at the **ordinary** centered cube. The opponent-owned gap is at least \(25g/36\). One source of inputs is any vector \(y\le 3\) with \(y\le F(y)\). Take the opponent-owned exit of \(y\) with player 0 rolling, and the negative of the roller-owned exit of \(y\) with player 1 rolling. Another source is either extremum alone, or any one real fixed point. Neither the fixed point nor the lower barrier must be symmetric. The earlier [engine estimates](obstruction.md) supply no certified inputs. A positive gap at a standard board remains open.

## Reproduction

```sh
lake build DoubleSix.DanceTake
make dance
python3 src/dance.py 1 1 1 1 1 1
```

The last command uses synthetic conditional means, with arguments in opponent-owned, roller-owned, centered order and each pair given low then high. The result has \(B^-=11/61,B^+=22/61,C^-=121/1098,C^+=22/61\). These illustrate the arithmetic only. Integer and rational strings are accepted. The program checks range and order. Establishing that the proposed exit inputs apply to a particular position is a separate proof obligation.

The [tests](../tests/test_dance.py) enumerate active branches of the owned equations independently, check both rights and both centered equations at rational inputs, and cross-check forced passes against the Python move generator. [Run log](../benchmarks/dance/exact.txt). The formal result concerns real arithmetic and decisions. The Python implementation and census are independently tested.
