# How far can two simultaneous cube comparisons go?

See also the [symmetric comparison game](toy.md), which rules out replacing the threshold by a smaller one using only the general cube and stopping assumptions.

Let \(R_0=(44-9\sqrt6)/20=1.0977296157\ldots\). For positive integers \(U,V\) the following are equivalent.

* \(U/V>R_0\).
* There is some real \(q>1\), with \(q^{6V}\le2\), for which the geometric award curves \(g(j)=q^{Vj}\), \(l(j)=q^{-Uj}\) admit a finite [Plan](../DoubleSix/StakePlan.lean) with initial coefficients \(x=y=1\), target \(z=2\), and stake one.

This is an **exact threshold for a class of proofs**. The class allows arbitrary real weights, an arbitrary number of matching steps, comparisons at unequal stakes and the splitting operation below. [Lean equivalence](../DoubleSix/StakeSharp.lean), [build](../benchmarks/split-lean.txt). In Lean the larger-ratio test is expressed as \(R\ge11/10\) or \(R\ge1,\ 176R-40R^2-145>0\). The equivalence with \(R>R_0\) follows by solving the quadratic. The formal proof includes explicit acceptance of 1.098 and exclusion of 1.097. Exclusion says nothing about the true match value at this ratio.

By the [standard game and score arguments](concentration.md), any such certificate gives
\[
   F(n,m)q^{Vn}\le q^{U(m-1)}
\]
for every opening score with \(n,m>0\) and every exponent cap \(k\ge1\), including one sufficiently large to admit all legal offers. Thus, along \(n\ge cm\) for any fixed \(c>R_0\), choose a rational \(U/V\) strictly between. The upper bound \(q^{-U}(q^{U-Vc})^m\) decays exponentially. The cap may vary with the scores. The previous construction required \(c>(1+\sqrt{17})/4\). The [kernel proof for standard matches](../DoubleSix/StakeMatch.lean) includes both an explicit rational slope 549/500 and the general result. [Build record](../benchmarks/stake-match.txt).

## The additional comparison

In the [single-game proof](concentration.md#the-single-game-principle) two positions have the same relative board, opposite rollers and current stake \(s\). Call their first-player probabilities \(X,Y\). The second player holds the first cube and the first player holds the second. Each row claims \(xX+yY\le z\), using actual continuation prices or a common rescaling. At a normal matched stake require, for \(f=1,2,3\),
\[
 xg(sf)+yl(sf)\le z,\qquad xl(sf)+yg(sf)\le z.
\]
Rolling and the pair of passes are covered by these tests. The unequal-stake test changes the argument of the second term in each expression from \(sf\) to \(2sf\).

Suppose the first player offers in the second copy. If the second player could match this offer in the first copy, let \(A\) be the first-copy rolling value and \(G,E\) the two accepted rolling values in order. A pass against the first-copy offer is covered as before. Otherwise the minimizing player can choose either continuation at the first-copy decision, giving at most \(\min(A,G)\). The second-copy offer gives at most \(E\). Use two inequalities with nonnegative weights \(0\le a\le y,\ 0\le b\le x\).
\[
 (x-b)A+(y-a)E\le u,\qquad aE+bG\le v,\qquad u+v\le z.
\]
The first compares stakes \(s,2s\), with both cubes controlled by the minimizing player. That player can refrain from further offers. The second is another matched comparison at \(2s\) with the copies interchanged. Their sum bounds \(x\min(A,G)+yE\). [Gate proof](../DoubleSix/StakeGate.lean). It does not require dividing a physical game, a randomization rule, or a corresponding partition of checker actions.

The split requires \(s>1\). At center use a full matched comparison first. If the first copy's counterfactual offer is unavailable only because \(s\ge m\), a loss ends the match and we still require \(xg(sf)\le z,\ yg(2sf)\le z\) at each nonfinal owned row. The two caps agree, so the other copy can never have an additional offer because of cap differences.

## Construction above the threshold

Choose \(R_0<r\le11/10\) strictly below \(U/V\). For any finite award horizon \(N\), the [power comparison](../DoubleSix/StakeGrowth.lean) supplies \(p>0,q>1\) such that \(q^{6V}\le2,\ pN\le1/4\) for \(N\ge6\), and
\[
 g(j)\le1+pj,\qquad l(j)\le1-rpj\qquad(1\le j\le N).
\]
We choose \(N\) at the end. At stake \(s\) use a normalized row
\[
 x=1,\quad y=d,\quad z=1+d+Hps,\qquad
 4/5\le d\le1,\quad H\ge\max(0,3(1-rd)).
\]
The ordinary tests follow since both possible excesses above \(1+d\) are bounded by \(psf\) times \(1-rd\) or \(d-r\). The sufficient-stake tests hold as \(g\le5/4\). The unequal-stake pair of weights \(1,1/2\) costs at most
\(3/2-(r-1)ps\). This holds for all three factors.

For a move to \(d'\le d\), both in the indicated interval, put
\[
 c=\frac{2d-1}{2-d'},\qquad a=c,\qquad b=cd'.
\]
The unmatched remainder \(1-b,d-a\) is proportional to \(1,1/2\), with nonnegative multiplier \(1-cd'\). The matched comparison uses weights \(c,cd'\). Its target is c times the next normalized target. Adding the two budgets proves the current row if
\[
  2cH'\le H+(r-1)(1-cd'). \tag{1}
\]
Use the first stake for a full match, then at stake two start at \(d=1,H=0\) and go to \(d'=1/r,H'=0\). Condition (1) holds. At later rows put \(H=3(1-rd)\). At \(d'=d\) the slack of (1), after multiplication by \(2-d'\), is
\[
 P(d)=(13r+2)d^2-(12r+15)d+2r+10.
\]
Writing \(D=176r-40r^2-145>0\), completion of the square gives \(P(d)\ge D/[4(13r+2)]\). Decreasing \(d'\) from \(d\) by at most \(e>0\) costs at most \(6re\) in this cleared inequality. Indeed the change is
\((d-d')[H+2(r-1)d-6r(2d-1)]\).
Take \(24r(13r+2)e\le D\) and \(d'=\max(4/5,d-e)\) until \(d=4/5\).

At the last row compare \(1,1/2\) at unequal stakes, paying for the remaining \(d-1/2\) of the second coefficient by the pass bound \(g(s)\). It suffices that \(H\ge d+1/2-r\), true at \(4/5\) for these \(r\). An integer \(i\) with \(4/5+ie\ge1\) and \(N=24\cdot2^i\) suffices. This is a finite construction even arbitrarily close to \(R_0\). [Local inequalities](../DoubleSix/StakeSplit.lean), [quadratic](../DoubleSix/StakeGap.lean), [iteration](../DoubleSix/StakeChain.lean), [choice of parameters](../DoubleSix/StakeAdvance.lean).

## Obstruction at and below the threshold

Take \(R=U/V,\ p=V(q-1)>0\). For all \(j\ge0\),
\[
 g(j)\ge1+pj,\qquad l(j)\ge1-Rpj.
\]
These follow from Bernoulli's inequality and the same [power lemma](../DoubleSix/StakeGrowth.lean). The ordinary test at equal unit weights already implies \(R\ge1\).

Suppose \(1\le R\le R_0\). Put
\[
 A=(13-10R)/3,\quad B=(7-4R)/6,\quad
 T(x,y)=3(x-Ry),\qquad G(x,y)=Ay-Bx.
\]
Then \(0\le B<A\le1\). We show **every** finite row satisfies
\[
 z-x-y\ \ge\ ps\max\{T(x,y),G(x,y)\}. \tag{2}
\]
This is impossible at the opening because \(G(1,1)>0\).

The \(T\) term is just the ordinary test at \(f=3\). For \(G\), an unequal-stake comparison costs at least the excess \(ps\max(x-2Ry,2y-Rx)\), by the two tests at \(f=1\). Multiplying the maximum by \(ps\) gives at least \(psG(x,y)\), using \(B=A/2+R-1\) and splitting at \(2y=x\). Any amount \(\lambda\) of the second weight assigned to passing costs at least \(ps\lambda\) in excess, sufficient since \(A\le1\).

It remains to check that a matched continuation with reversed weights pays its part of the current claim. In fact
\[
  2\max\{T(x,y),G(x,y)\}\ge G(y,x).
\]
Use weights \((A+2B)/(6+2B)\) and \((6-A)/(6+2B)\) on the two left alternatives. The coefficient of \(x\) becomes \(A\), and the coefficient of \(y\) exceeds \(-B\) by
\[
 \frac{40R^2-176R+145}{6(6+2B)}\ge0.
\]
Since \(G\) is linear, the three contributions to a row add, proving (2) by induction over all permitted constructors. [Dual inequalities](../DoubleSix/StakeDual.lean), [row induction](../DoubleSix/StakeBlock.lean), [equivalence](../DoubleSix/StakeSharp.lean).

## Finite examples and reproduction

For numerical estimates keep two bases \((a+1)/a,\ b/(b+1)\). Each certificate proves \(F(n,m)\le (a/(a+1))^n ((b+1)/b)^{m-1}\). The [87 additional records](../certs/split.txt) cover 1,494 stake levels. The [older 68](../certs/rates.txt) remain useful at short scores or large ratios. The reader takes the smaller upper bound.

| Points needed | Opposing points needed | Selected \((a,b)\) | Upper bound |
|---:|---:|---:|---:|
| 13,000 | 10,000 | (390, 316) | 0.184 |
| 14,000 | 10,000 | (220, 172) | 0.00398 |
| 15,000 | 10,000 | (96, 70) | 0.000001229 |
| 1,200,000 | 1,000,000 | (2000, 1707) | 0.000000682 |

The [first three rational comparisons](../DoubleSix/StakeGate.lean) use kernel integer reduction. [Longer examples](../benchmarks/split-bounds.txt) use directed arithmetic. Near the limiting ratio the number of games needed before the estimate becomes useful grows rapidly.

Each record starts with \(a,b,W\) then quadruples \((i,j,u,v)\). The new tables use \(W=2^{224}\). Initialize \(x=y=W,z=2W\). Keep integer upper bounds \(P,Q\) on the two powers in units \(1/W\), initially rounding each base upwards. Square both bounds with upward rounding when going to twice the stake. Each test within a row uses powers of these bounds of degree at most six. The center quadruple uses \(j=x,u=0\), checks \(v+(y-i)P/W\le z\), and carries \(i,j,v\) to the next stake. The last uses \(j=v=0\), checks \(u+(y-i)P/W\le z\), and compares \(x,i\) at unequal stakes against \(u\). Intermediate quadruples use the split above, with \(a,b\) in that formula replaced by \(i,j\). The two budget fields refer to the row as a whole and are independent of the scaling of the power bounds.

```sh
make rates
lake build DoubleSix.StakeSharp DoubleSix.StakeMatch
python3 src/rate_query.py 15000 10000 --series
# Optional LP search
make search-rates
```

[Python replay](../src/check_split.py) uses a common integer denominator. [Lean](../DoubleSix/StakeRows.lean) clears the two denominators separately, proves [directed squaring](../DoubleSix/StakeLimb.lean) and checks all rows with kernel arithmetic. [Tests](../benchmarks/split-replay.txt) include exact rational powers through depth nine and negative examples. The LP is only a proposal. Its objective maximizes the least slack after subtracting the constant parts of the prices and rescaling each row. The [script](../scripts/split_search.py) rounds only the coefficients from the LP and recomputes every budget from rational upper bounds. Candidate discovery need not be identical between versions of the optimization library.
