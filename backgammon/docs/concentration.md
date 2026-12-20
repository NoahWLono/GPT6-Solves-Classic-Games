# A geometric bound when both scores grow

A [stronger comparison and sharp threshold](split.md) lower the sufficient ratio to approximately 1.09773. This page explains the first construction and the common single-game argument.

Write \(F(n,m)\) for the first player's match-winning probability at a new standard game, with \(n,m>0\) points still needed, before using Crawford. A common exponent cap \(k\ge1\) can be chosen separately for each match. In particular, take it large enough to include all effective redoubles.

Let \(R_*=(1+\sqrt{17})/4\), approximately 1.2807764. For **each rational** \(U/V>R_*\) there is a real \(q>1\), independent of both scores and the cap, such that
\[
 \boxed{\quad F(n,m)\, q^{Vn}\le q^{U(m-1)}.\quad}
\]
In particular, if \(n\ge cm\) for fixed real \(c>R_*\), choose \(U/V\) strictly between them. Then \(F(n,m)\le q^{-U}(q^{U-Vc})^m\) tends to zero exponentially. This is a sufficient condition. The argument leaves open the best threshold and the behavior at smaller proportional deficits. The [fixed-opponent and sublinear bounds](strips.md) address a different regime.

## Numerical examples

The [68 integer certificates](../certs/rates.txt) supply separate, more useful exponential bounds. For each listed pair \(A,B\),
\[
 F(n,m)\ \le\ \left(\frac A{A+1}\right)^n
                 \left(\frac{B+1}B\right)^{m-1}.
\]

| Points needed | Opposing points needed | \(A,B\) | Strict upper bound |
|---:|---:|---:|---:|
| 1,000 | 500 | 31, 18 | 0.00849 |
| 2,000 | 1,000 | 31, 18 | 0.0000761 |
| 15,000 | 10,000 | 160, 113 | 0.0047 |

The rational tests in [StakeNumbers](../DoubleSix/StakeNumbers.lean) prove these decimal inequalities from the single-game principle below using exact integer powers. At small scores the [separate table](envelope.md) is often much tighter.

**Formal status.** The [kernel proof](../DoubleSix/StakeMatch.lean) connects the integer witnesses and parameterized construction to the standard checker and cube rules. It uses [checker decisions](../DoubleSix/StakeTurns.lean), [ownership](../DoubleSix/StakeRights.lean), and [induction on value iteration](../DoubleSix/StakeInvariant.lean), including the stronger split construction. [Build record](../benchmarks/stake-match.txt).

## The single-game principle

Consider an interior score \(n,m>1\) and a proposed upper bound \(H>0\) at the opening. Use normalized prices \(g(j),l(j)\) for winning and losing, so the actual match probabilities on those awards are at most \(H g(j)\), \(H l(j)\). The same holds for passed doubles. Subtraction of points is saturated at zero.

Compare **two copies** at the same score and relative board with opposite rollers. Each side's checker list is in its own coordinates, with the player on turn listed first. In the first copy the second player controls the cube, in the other the first player controls it. At the opening both cubes are centered and the initial weights are equal. For stake \(s\) in each, write \(X,Y\) for the first player's match probabilities in the two copies. A row \((s,x,y,z)\) of the certificate claims
\[
 xX+yY\le Hz
\]
at every such board and either orientation of the roller. The initial row is \((1,1,1,2)\). All weights and targets are nonnegative.

For two possibly unequal stakes \(s,r\) require the following terminal inequalities for every \(f\in\{1,2,3\}\).
\[
 xg(sf)+yl(rf)\le z,\qquad xl(sf)+yg(rf)\le z. \tag{1}
\]
At each row test (1) at \(r=s\). In particular \(f=1\) covers the outcome when both offers are passed.

### Checker play and chance

Suppose the inequality holds for every continuation after a roll. Pair equal dice and use the **same legal checker turn**. A win in one copy is paired with a loss of the same type in the other. Otherwise, roller identities reverse but the relative board is still the same. At an optimum in the copy maximizing the first player's probability, the other copy can choose this turn while minimizing. The inequality therefore holds at the two optima, even though the actual optimal moves may differ. Averaging proves it for rolling. For the opening, pair each ordered roll with its reversal, which interchanges the roller while preserving the legal turns. Thus the initial pair gives \(2F(n,m)\le 2H\).

### Responses to doubles

It suffices to consider a new offer by the **first** player in the second copy. Extra offers by a minimizing player can only help the upper bound. At the center interchange the copies if necessary. For an owned cube, if its owner is off roll, neither copy has an offer.

Choose \(0\le t\le y\). If the second copy offers, its value is at most both the pass award and the continuation on taking. Use the pass bound with weight \(y-t\), leaving a new budget
\[
 z' = z-(y-t)g(s). \tag{2}
\]
There are three cases.

1. **Matched offer.** If \(s<m\), an available first-player offer in the second copy implies a legal opposing offer in the first. They have the same exponent and the same cap. For the reply in the first copy the pass case is bounded using (1) and passing in the second. If taken, use the reduced budget (2). After two takes the cube owners reverse, so continue at \((2s,t,x,z')\) with the copies interchanged. The roll after a take is compulsory. Only the roll comparison for the new row is needed at this point.
2. **Sufficient stake.** At a nonfinal row with \(s\ge m\) the corresponding offer in the first copy may be illegal. Roll in the first copy and take with full weight \(y\) in the second. Both cubes are now controlled by the second player. That player can forgo all further offers. Any first-player loss at either stake ends the match. Require \(xg(sf)\le z,\ yg(2sf)\le z\) for all three factors at each nonfinal row with \(s>1\). No such extra check is needed for the initial stake, because \(m>1\).
3. **Final row.** Require \(s>1\). Roll in the first copy, use (2) in the second. Again both cubes after the take belong to the minimizing player. Apply (1) at \((s,2s,x,t,z')\) and dispense with further offers.

These arguments can be applied simultaneously to finite Bellman iterates initialized at zero match probability, including the additional configurations where both cubes are controlled by the second player. The inequalities at time zero follow from \(z\ge0\). The next roll always uses the preceding iterate. Uniform bounded-game convergence from the [stopping theorem](theory.md) therefore passes all comparisons to the exact values, even for positions with repeated hits. This proves the single-game principle.

## Score induction

Suppose \(a>1,\ 0<b\le1,\ a^6\le2\) and the initial plan is valid for \(g(j)=a^j,\ l(j)=b^j\). At \(s=f=1\), \(a+b\le2\), which implies \(ab\le1\). The [score recurrence](../DoubleSix/StakeBound.lean) proves
\[
 F(n,m)a^n b^{m-1}\le1 .
\]
Use \(H=1/(a^n b^{m-1})\) and induction on \(n+m\). For each \(j>0\) the winning continuation is bounded by \(H a^j\), also on overshooting the target. The losing continuation is bounded by \(H b^j\), with zero when the other side reaches its target. Scaling a plan by \(H\) gives the required bound by the previous section. At \(n=1,m\ge2\) use \(ab\le1\). At \(m=1\) the [Crawford comparison](point-prices.md) gives \(F(n,1)\le 2^{-\lceil n/6\rceil}\), as needed by \(a^6\le2\).

## Why a finite plan always exists above the stated ratio

Choose \(R=U/V>R_*\). The interval
\[
 \max(1/2,1/R) < d < \min(1,R-1/2)
\]
is nonempty since \(R(R-1/2)>1\). Select \(\max(1/d,d+1/2)<r<R\) and \(0<e\le1\) such that \(1+e\le rd\) and \(d+1/2+e\le r\). Choose an integer \(h\ge1\) with \(1\le d+he\), and put \(N=6\cdot4^h\). [Parameter proof](../DoubleSix/StakeRate.lean).

Take \(M>0\) large enough that
\[
 5VN\le M,\qquad rV(M+UN)\le U(M-VN).
\]
This is possible because \(rV<U\). Put \(q=1+1/M,\ a=q^V,\ b=q^{-U},\ p=V/(M-VN)\). For \(1\le j\le N\),
\[
 a^j\le1+pj,\qquad b^j\le1-rpj,\qquad pN\le1/4.
\]
Indeed \(M+i\le M q^i\) and \(q^i(M-i)\le M\) follow by induction. Apply them at \(Uj\) and \(Vj\) and use the choice of \(M\). In particular \(a^6\le2\). [Power bounds](../DoubleSix/StakeGrowth.lean).

At even levels let \(s=4^i,\ x=1,\ y=\max(d,1-ie)\). Maintain \(z\ge x+y-e p s\), where \(e p s\) denotes the product \(e\cdot p\cdot s\). At a nonfinal even level assign \(t=\max(d,y-e)\) to taking. At the next, odd, level the weights are \(t,1\). Assign full weight one to taking there. Equation (2) preserves the required budget because \(y-t\le e\) and the stake doubles at each step.

Both weights always belong to \([d,1]\). The excess of the first left side in (1) over \(x+y\) at equal stakes is bounded above by \((x-ry)psf\le-e p s\), and similarly in the other direction. The sufficient-stake case holds since \(g(j)\le5/4\), each weight is at least \(1/2\), and \(e p s\le1/4\). Stop at stake \(4^h\) with weights \(1,d\). Use \(t=1/2\), so that both asymmetric terminal inequalities have excess at most \(-(r-1)psf\) over \(1+1/2\). The budget permits this because \(r-1\ge d-1/2+e\). [Inequalities](../DoubleSix/StakeSlope.lean) and [finite induction](../DoubleSix/StakeClimb.lean).

This construction establishes existence but can require a very large \(M\). The 68 concrete certificates instead check (1) and (2) with the actual powers. Their depth and slope need not follow this parameter selection.

## Reproduction

```sh
make rates
lake build DoubleSix.StakeNumbers
python3 src/rate_query.py 1000 500 --series
python3 src/rate_query.py 130000000000000000000 100000000000000000000
# Optional weight proposal with NumPy and SciPy
make search-rates
```

Each line in [rates.txt](../certs/rates.txt) has integers \(A,B,w\), followed by pairs \((t,z')\) in order from stake one. Start with \(x=y=w,\ z=2w\). Test \(z'+(y-t)g(s)\le z\), permitting downward rounding of \(z'\). [Lean](../DoubleSix/StakeDigits.lean) clears denominators and checks the [entire catalog](../DoubleSix/StakeCatalog.lean). [Python](../src/check_rates.py) evaluates the same inequalities with fractions. [Examples](../benchmarks/rate-values.txt) use directed arithmetic for display. At a fixed number of plans each displayed bound takes logarithmically many multiplications in the scores. The last comparable stake, not the score, controls verification of the plan. The optional LP proposal uses a few variables per stake. It has no role in final acceptance.
