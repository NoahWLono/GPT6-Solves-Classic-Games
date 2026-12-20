# Complete four-away play with one original checker

On the 24-point board with **one original checker each**, all [three-away](third.md) contexts are also the full set of cube contexts with four points to go. The opponent needs \(n\ge2\) and Crawford remains available. The context list is unchanged because the eligibility thresholds are powers of two. The rewards change. Again call the player needing \(n\) the trailer regardless of who leads.

[Replaying the four-away trace](../benchmarks/check-four.txt) proves optimal checker play and all offers and responses, including conditional actions, at all scores and all 601 live positions in each orientation. The proof covers contact, hitting, the bar, gammons and backgammons. Start positions have one man each on 24. It does not extend to the last checker of a fifteen-checker game, whose board wins are singles.

## Sharp cutoff

The same reachable centered board as in [the three-away witness](third.md#an-infinite-extension-and-a-sharp-threshold) determines the earliest score at which one shared optimal policy works for every later score. The trailer rolls from 9 with the leader on 10. The leader would pass in either case. The two candidate values below are multiplied by the same \(r^n>0\) within each row and rounded for display.

| Trailer away | Roll | Double and pass | Optimal action |
|---:|---:|---:|---|
| 134524 | 655.2704703572 | 655.2704701412 | Roll |
| 134525 | 655.2752888287 | 655.2752894538 | Double |

The [witness check](../benchmarks/four-witness.txt) uses unrounded bounds and gives strict margins exceeding \(215926/10^{12}\) and \(625015/10^{12}\) respectively in these units. There is also a reversal on a leader turn with the leader on 9 and the trailer on 11. A hypothetical offer elicits a pass at 37843 and a take at 37844. The leader prefers to roll at both scores.

The three-away cutoff is 173637, so increasing the leader's points to go can *decrease* the score at which an optimal policy can be fixed.

## The additional loss coordinate

Write \(Q_n=F_4(n)\), \(G_n=F_3(n)\), \(P_n=F_2(n)\), \(C_n=F_1(n)\) for pre-Crawford opening probabilities at positive distances. Use \(Q_0=1,\ Q_1=1-C_4\). Losses of one, two and three points give \(G_n,P_n,C_n\) respectively. The nine winning coordinates are still \(Q_{n-j}\) for \(j=1,2,3,4,6,8,12,16,24\), with negative subscripts replaced by zero. Reuse the [award chart and finite box proof](third.md#trace-and-replay) with these twelve coordinates. The 71,514-byte [trace](../certs/four.plan) has header `four-v1`. It has 11,420 bit changes in 230 policy intervals, counting the initial settings. Verification reconstructs 433 distinct cube charts (520,466 board rows), checks 2,044 boxes, and settles 1,911 close comparisons directly by exact rational equality. The largest normalized opening interval width is \(257598530/2^{192}\) during verification.

The joint [verifier](../src/check_three.py) first proves the three-away statements, then checks the four-away policy using the independently reconstructed three-away values, including exact rational replay against the full five-point solution for \(2\le n\le5\). The proposal's rounded score input never enters this proof.

## Infinite extension

Define \(D=I-\sum_{j=1}^6 h_j S^j\) where \(Sx(n)=x(n-1)\) and the \(h_j\) are the [stationary post-Crawford win probabilities](series.md). The reconstructed opening coefficient vector of the final policy gives
\[
 DQ=b_2P+b_3C,\qquad b_2>0,\quad b_3>0.
\]
This identity holds at a score if the proposed policy passes its tests there and earlier awards have the claimed prices. The coefficient of \(G\) vanishes. The three-away term is still needed to establish optimality on general boards.

Write a local test as
\[
 w(n)=\sum_{j>0} z_j Q_{n-j}+uG_n+vP_n+w' C_n.
\]
For all sufficiently late \(n\), \(DG=b_2 C\), \(DP=DC=0\). The verifier checks equality of the two \(b_2\) coefficients exactly. Provided the four-away recurrence holds at earlier required lags,
\[
 (Dw)(n)/b_2=\sum_{j>0}z_j(P_{n-j}+B C_{n-j}) + u C_n,\qquad B=b_3/b_2 .
\]
The right side obeys the homogeneous recurrence, with no dependence on \(Q\). At each of the six scores 175995 through 176000 the verifier checks its sign by substituting \(P+BC\) in every winning coordinate, \(C\) in the first loss coordinate and zero in the others. This check is in addition to the original sign test. The three-away recurrence holds from 173637, and every lag is at most 24, so both checks propagate from this point. Nonnegativity of the new test gives \(w(n)\ge\sum h_jw(n-j)\ge0\). Thus every local optimality test passes and the opening recurrence is justified at the new score, completing the induction. The finite portion already proved the unchanged strategy from 134525 through 176000.

[Lean](../DoubleSix/Coupled.lean) proves the general induction with signed stencils and known terms from the previous score layers. It also proves a sufficient condition with any finite number of iterated residuals, requiring six seeds per level when the top level is homogeneous. A [further formal lemma](../DoubleSix/Fourth.lean) proves the four-away reduction, including the extra Crawford term, from the three earlier opening recurrences and the transformed sign tests. The coefficient and sign checks for the particular game run in Python. The game-specific certificate is not checked by the Lean kernel.

## Reproduction

```
make check-fourth
make reproduce-fourth
python3 src/third_query.py 134524 --four --board 9 10 --dice 2 1
python3 src/third_query.py 134525 --four --board 9 10 --dice 2 1
python3 src/third_query.py 37844 --four --leader-rolls --board 9 11
python3 src/third_query.py 1000000 --four
python3 src/third_query.py 10000000000000000000000 --four --tier four-T --board 25 25 --dice 3 4
```

[Examples](../benchmarks/fourth-query.txt), [tests](../benchmarks/fourth-test.txt) and [complete independent replay](../benchmarks/check-fourth.txt). When \(n=1\) exchange the players and read the Crawford game at four-away with [post_query](../src/post_query.py).

The [fourth index](../certs/fourth.index.xz) uses the [third index layout](third.md#query-and-reproduction), with header `fourth-v2`, \(b_3\) appended to the coefficient vector and \(Q\) replacing \(G\). Recover \(G\) from the preceding index. For the tail advance the last six \(Q\) and \(P\) coordinates together. The first row is \((h,b_2h+b_3d)\), since \(C_n=\sum_j d_jP_{n-j}\) and \(P_n=\sum_j h_jP_{n-j}\). Binary powering and final rolling steps take logarithmically many matrix operations.
