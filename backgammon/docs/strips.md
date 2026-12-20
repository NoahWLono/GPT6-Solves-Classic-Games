# Match bounds when both players have points to go

These are **fresh-game** bounds. Use the [standard match rules](rules.md), a fair opening, Crawford and all relevant redoubles. Write \(F_m(n)\) for the probability of winning the match for the side needing \(n\) points against a player needing \(m\), before Crawford has been used. Call them trailer and leader, respectively, throughout a single game even if the names no longer reflect their scores. At one away the next game is Crawford. The [one-away law](series.md) supplies \(P_n\) (after Crawford), \(C_n\) (during Crawford), the post-Crawford opening operator \(H\), and the unique \(t>1\) with \(H((t^j)_j)=1\). Each game variant uses its own parameters. At a new opening

\[
 F_m(0)=1,\quad F_{m\le0}(n)=0\ (n>0),\quad
 F_1(n)=C_n,\quad F_m(1)=1-C_m.
\]

Set \(P_n=1\) for \(n\le0\) and saturate a winning award at zero away. The three inequalities
\[
 P_n/2\le C_n\le P_n\le1/2 \qquad(n\ge1)
\]
follow by playing for wins with no cube (at least \(P_{n-1}/2\)), allowing the trailer to offer, and monotonicity of \(P\).

## Standard game, all scores

[Further all-score bounds](point-prices.md) give a point-by-point lower increment and a different upper bound at the exact exponential rate. They also give parameter-free integer bounds.

Define
\[
 B_a(k,b)=\sum_{i=0}^b {k\choose i} a^i,\qquad
 a=(1-t^{-1})(1-t^{-2}),\qquad L=t^{-5}/2.
\]
For \(n,m\ge1\),
\[
 \boxed{L t^{-n} B_a(\lfloor n/12\rfloor,\lfloor(m-1)/6\rfloor)
 \ \le\ F_m(n)\ \le\ {n+m-1\choose m-1}P_n.}
\]
For \(m\ge2\) we also have \(F_m(n)\ge P_n\). Intersect with the reverse bounds \(F_m(n)=1-F_n(m)\) and with \([0,1]\). These use the actual fifteen-checker game parameter, whose numerical value is unknown. Explicit weaker bounds use \(2^{1/6}\le t\le2\) and \(t^{-n-5}\le P_n\le t^{-n}\).

**Consequence.** Along *every* sequence of positive \(m=o(n)\),
\[
 \lim_{n\to\infty} F_m(n)^{1/n}=t^{-1}.
\]
Indeed \(\log {n+m-1\choose m-1}\le m\log(e(n+m)/m)=o(n)\). No fixed score ratio or common policy is assumed. For fixed \(m\), the lower bound recovers a growing polynomial factor of degree \(\lfloor(m-1)/6\rfloor\). For the game with one original checker per side, a larger exponent and the [exact leading constant](strip-limits.md) are available.

## Security comparisons

**A strategy that survives extra cube rights.** Induct on \(n\) for \(F_m(n)\ge P_n\) at \(m\ge2\). The cases \(n=0,1\) are immediate. For the current game simulate an optimal post-Crawford trailer at \(W_n(j)=P_{n-j}\). Follow all checker actions on the actual board, and offer as directed. If the leader makes an extra offer, accept, then stop offering for the game. Continue to simulate the original checker strategy, treating this extra offer as absent. If a simulated offer from the center is now unavailable, simulate acceptance. After one extra offer the trailer holds the cube, so the leader cannot offer again. Each simulated win pays at least as many points in reality, and losses give a nonnegative continuation. The simulated leader's actions form a legitimate history strategy. Apply the induction hypothesis and monotonicity of \(P\) on every win. The argument works against mixed play and requires no assertion about optimal use of the new rights.

**Pascal upper bound.** Suppose a leader board win always gives at least \(g\) points and the upper bound \(F_m(n)\le P_n\) is known through \(m=g\). For the standard game use \(g=1\). For one original checker use \(g=2\) by the [two-away certificate](series.md#every-two-away-score-in-the-one-checker-game), including \(F_2(1)=1/2\). Let \(q=\lfloor(m-1)/g\rfloor\). We prove
\[
 F_m(n)\le {n+q\choose q}P_n.
\]
Work by induction on \(m\), then \(n\). At \(n=0\) the bound is one, and for \(n=1,q\ge1\) it is at least one. For \(n,m\ge2,\ m>g\), the leader can decline every voluntary offer opportunity and use an optimal post-Crawford defense at \(W_n\). The trailer has exactly the simulated cube rights. Each trailer win, including a pass, has price at most \({n-1+q\choose q}P_{n-j}\) for its positive award \(j\). Each loss has price at most \({n+q-1\choose q-1}P_n\), since the second score level falls by at least one. The first contribution is bounded by the simulated security value times its binomial factor, and the second by the full bound on a loss. Pascal's identity gives the result.

## A lower increment even against a redouble

Normalize \(X_m(n)=t^n F_m(n)\). The elementary bound gives \(X_m(n)\ge L\). Fix \(n\ge12,m\ge7\). Suppose \(0\le Y\le D\) and
\[
 X_m(n-j)\ge D\ (1\le j\le12),\qquad
 X_{m-j}(n)\ge Y\ (1\le j\le6).
\]
Then \(X_m(n)\ge D+aY\).

Simulate a trailer securing the value one at the exponential awards of \(H\). Accept a leader's unit offer and continue as before. Modify the response to a leader **redouble at two**. Pass with probability \(1-t^{-2}\), earning at least \(Y\) in the normalized match price after the two-point loss. Accept with probability \(t^{-2}\) and continue using the simulated checker strategy without further offers. Couple this experiment to the play that always accepts, defining future actions and rolls even if the real coin stops the game. There is at most one such coin.

On a simulated win with factor \(f\ge1\) after that redouble the weighted winning branch alone contributes at least \(t^{-2}D t^{4f}\ge D t^{2f}\). On a simulated loss there, use just the pass contribution. Without the redouble, every simulated win receives at least \(D\) times its exponential award, while a loss costs at most six points and earns at least \(Y\). If \(p\) is the simulated probability of winning by any means, its exponential win mass is at least one by security and at least \(tp\) by the minimum prize. Consequently the normalized price is at least
\[
 D\max(1,tp)+(1-p)(1-t^{-2})Y\ \ge\ D+aY.
\]
The left side is minimized at \(p=1/t\) since \(Y\le D\).

For \(k=\lfloor n/12\rfloor,\ b=\lfloor(m-1)/6\rfloor\), induct with \(D=L B_a(k-1,b)\) and \(Y=L B_a(k-1,b-1)\). The base \(k=0\) or \(b=0\) uses the elementary bound. Both arguments of \(B_a\) are monotone, and \(B_a(k,b)=B_a(k-1,b)+a B_a(k-1,b-1)\) for positive arguments, as required.

[UpperScore](../DoubleSix/UpperScore.lean) and [LowerScore](../DoubleSix/LowerScore.lean) prove the scalar inductions, including truncated binomial increments. The full game comparisons are now proved in [ScoreCeiling](../DoubleSix/ScoreCeiling.lean) and [ScoreFloor](../DoubleSix/ScoreFloor.lean) for every positive exponent cap. The Lean proof uses the affine comparison explained [here](point-prices.md) to absorb the redouble. The full opening law for \(P\) has its own [Lean proof](../DoubleSix/PostScores.lean).

## One original checker each, all scores

Here \(q=\lfloor(m-1)/2\rfloor\). The full-board variant starts with a single checker on each 24 point. All board wins are gammons or backgammons. With the same notation for this variant's own post-Crawford law,
\[
 \boxed{\frac{31}{50} P_n B_{1/108}(\lfloor n/6\rfloor,q)
     \ \le\ F_m(n)\ \le {n+q\choose q}P_n.}
\]

The [gate test](../scripts/strip_gate.py) replays the exact [post-Crawford charts](series.md), and establishes three useful numerical facts.

1. \(C_n\ge31P_n/50\) for every positive \(n\).
2. \(P_{n-4}\ge(109/108)P_n\) from \(n=4\).
3. Among 30 possible openings, ten move the trailer to distances 14 through 18 with the leader to play from 24. At these boards, the dead two-cube trailer price at \(W_n\) exceeds the centered post-Crawford price by at least \(P_n/36\) for \(n\ge18\).

Each comparison is checked rationally through 38. Every quantity in the differences from 33 through 38 extends by the same six-term nonnegative recurrence from 39 onward. For the second comparison use the recurrence for the lagged \(P\) as well. A proposed earlier start at 12 for the third comparison fails at score 13 and distance 18. [Replay log](../benchmarks/strip-gate.txt).

Induct as in the upper bound. For \(m=1,2\) the claim is known. For \(m\ge3,\ n<18\) use \(F_m(n)\ge P_n\) and \((31/50)(109/108)^2<1\). Put \(k=\lfloor n/6\rfloor,\ D=(31/50) B_{1/108}(k-1,q)\), \(Y=(31/50) B_{1/108}(k-1,q-1)\) when \(k\ge3\). We need the lower bound \((D+Y/108)P_n\).

Simulate the optimal post-Crawford trailer at \(W_n\), accepting every extra leader offer. Every win pays at least \(D\) times the corresponding simulated price. For awards at most six this follows immediately by induction. A real award of eight or twelve implies that the leader redoubled from two. The simulated award was four or six. The factor \(B\) may have lost one additional level, but \(B(k-1,q)\le (109/108) B(k-2,q)\). The second numerical fact and monotonicity pay for this loss.

At each of the ten indicated openings, condition on the leader's first action.

* If the leader rolls, 6-6 wins an immediate two-point gammon. In addition to all simulated win prices, this gives at least \(Y P_n/36\) by induction at \(m-2\).
* If the leader offers, accept and optimize the dead two game using \(W_n\), keeping the cube. This earns at least \(D\) times the dead price and therefore at least \(D P_n/36\) above \(D\) times the centered price on this board.

The opening is unique for each die pair. Security holds conditionally at every branch. Averaging adds at least \(10 Y P_n/(30\cdot36)=Y P_n/108\), closing the induction.

## Queries

```
make check-strips
python3 src/strip_query.py bounds 1000000 3
python3 src/strip_query.py bounds 3 100 --digits 30
python3 src/strip_query.py bounds 1000000 4 --elementary
```

The [reader](../src/strip_query.py) uses directed integer arithmetic and the certified tables through four-away. At three and four points to go it uses the [third](third.md) and [fourth](fourth.md) indexed solutions, with up to 40 significant digits. Use `--elementary` to inspect the binomial bounds for those scores. It exchanges players when convenient and uses the exact tied opening. Time is logarithmic in \(n\) for each fixed \(m\), with up to \(O(m)\) extra binomial steps for general \(m\). These probability intervals certify values only. The [limit theorem and policies](strip-limits.md) give additional information at every fixed opposing score.
