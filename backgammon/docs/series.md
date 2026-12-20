# Exact play across infinitely many scores

For **one original checker per side** on all 24 points, a finite certificate gives optimal decisions for every score with one player one point from winning. It covers the opening, every one of the 601 relative live boards in either orientation (including bars), conditional checker moves after declining a chance to offer, takes, passes, Crawford play and post-Crawford play. With just one original checker a board win is always a gammon or a backgammon. This scoring distinction matters. For the last checker of a standard side, a board win is a single.

Run from the backgammon directory with Python 3.11 or newer.

```
make check-post
make reproduce-post
python3 src/post_query.py 32 --board 9 10 --dice 3 1
python3 src/post_query.py 33 --board 9 10
python3 src/post_query.py 5 --tier crawford --leader-rolls --board 25 25 --dice 6 6
python3 src/post_query.py 500 --tier paid --board 4 22
python3 src/post_query.py 1000000
python3 src/post_query.py 10000000000000000000000 --digits 30
```

The command takes the trailer's points to go. Distances are to the owning player's off-tray, with 25 the bar. Use a pair whose sum differs from 25 (for instance `4 22`). A proposed move reports the two resulting distances in **opponent, mover** order. A zero indicates a bear-off. To realize a move, use either legal full dice trace ending there. Without a board the query is for a fresh opening. The first given opening die belongs to the trailer. Stake one is centered, and `paid` is the leader's two cube after a take. All utilities here are match-winning **probabilities for the trailer**, including when the leader rolls.

## The general opening operator

The following argument also applies to the standard game. Write \(P_n\) for a fresh post-Crawford game with the trailer \(n\) away and leader one away. Let \(P_n=1\) for \(n\le0\). Define \(H(v)\) as the optimal trailer value at the opening with these rules for one game.

* Each win by the leader ends the match, paying zero to the trailer.
* A trailer board win pays \(v_j\) for the points won. The trailer can offer at the unit center before rolling. A pass pays \(v_1\). On accepting, the leader holds a dead two cube.
* At one-away apiece there is no legal offer. Using the same operator at \(n=1\) is harmless. The special rewards all equal one, the leader can take without changing any checker payoff, and offering gives the trailer no improvement.

Only \(j\in\{1,2,3,4,6\}\) are needed. Index the unused fifth coordinate as zero in all coefficient vectors. At all positive scores

\[
  P_n = H(W_n),\qquad W_n(j)=P_{n-j}.
\]

The Crawford opening \(C_n\) uses the same continuation vector with a different game operator disabling the cube. This is because the next game follows Crawford even when the trailer remains behind. At double match point the fair opening gives \(1/2\).

The stopping result for bounded games gives a unique value at every bounded reward vector, including rewards greater than one. The action set is independent of the rewards. Thus \(H\) is monotone, positively homogeneous and continuous (in fact 1-Lipschitz in the maximum norm). Fix both players' strategies to see these properties for expectation, then take the security extrema. Symmetry and fair opening dice give \(H(\mathbf1)=1/2\). Consequently the probabilities are positive, nonincreasing and satisfy

\[
  \tfrac12 P_{n-1}\le P_n,\qquad
  P_{n+m+5}\le P_n P_m\le P_{n+m}.
\]

For monotonicity compare two successive windows inductively. For the product bounds fix \(n\), induct on \(m\) and compare the scaled window \(P_n W_m\) with the windows at \(n+m\) and \(n+m+5\). Where \(m<j\) the middle entry is \(P_n\) and the outer inequalities follow from monotonicity. The offset five covers any overshoot.

## Exponential decay without assuming stationarity

Define \(f(t)=H((t^j)_j)\). For \(1\le t\le u\), scaling and order give

\[
 (u/t) f(t)\le f(u)\le (u/t)^6 f(t).
\]

There is a unique \(t\) in \([2^{1/6},2]\) with \(f(t)=1\). Indeed \(f(1)=1/2\), \(f(2)\ge1\), and the inequalities imply strict growth and continuity. The following inequalities hold for all \(n\ge0\).

\[
 t^{-n-5}\le P_n\le t^{-n}.
\]

Inductively compare \(t^n W_n(j)\) and \(t^{n+5}W_n(j)\) with \(t^j\). If \(j>n\ge1\), both comparisons follow from \(n<j\le n+5\). Apply \(H\) and scale. In particular \(P_n^{1/n}\to1/t\).

The rate is **algebraic of degree at most six**. Fix a pure optimal policy pair for the one-game payoff at the root. Its absorption probabilities \(h_j\) for trailer wins by \(j\) points are rational. The finite transient transition matrix \(Q\) is rational and \(I-Q\) is invertible by stopping, so this follows by solving the linear hitting equations. Then \(\sum_j h_j t^j=1\) gives the polynomial, whose constant term is \(-1\). Rational bisection using exact bounded-game solutions would isolate the root to any requested width. This degree bound does not make computing the coefficients cheap. There is no claim here that actual finite-score policies always settle down.

## Two finite proofs of a fixed tail

**An invariant interval.** If the six successive ratios through \(N\) satisfy \(a\le P_{i-1}/P_i\le b\), then \(aW_{N+1}\le W_N\le bW_{N+1}\). Apply \(H\) to prove the next ratio belongs to the same interval. This repeats forever. Dividing by \(P_{n-1}\), each entry of a later window lies in \([a^{j-1},b^{j-1}]\). Our first certificate checks the entire Cartesian product of these intervals with \(a=4922/4096,\ b=4923/4096\). Signed differences use lower endpoints for positive coefficients and upper endpoints for negative coefficients, and the opposite for the upper bound. This succeeds at scores 36 through 41, so one policy works from 42 onward.

**A sharper linear test.** For a fixed policy pair, solve the bounded game once per unit award. At every node the result is linear in the rewards. Include all deviations by both players, even within turns where a double would normally occur. Conditions for optimality are homogeneous linear inequalities \(L_i v\ge0\). They define a cone \(D\). If the conditions hold, Bellman optimality gives \(H(v)=h\cdot v\), where each \(h_j\ge0\).

Suppose six successive \(W_n\) starting at \(n=N\) lie in \(D\). For \(m=N+6\) each of the six previous windows has passed. For \(1\le k\le6\),

\[
 W_m(k)=P_{m-k}=\sum_j h_j P_{m-k-j}
                =\sum_j h_j W_{m-j}(k).
\]

Every test remains nonnegative on that combination. Thus \(W_m\in D\) and induction continues. This uses no strict margin for ties. It permits a proof even when no useful independent coordinate box works. Only six initial vectors are needed because no game scores more than six points under these rules.

For the one-checker certificate the second test succeeds starting at **33**. This threshold is sharp for a common policy valid on the whole domain. With the trailer on 9 and leader on 10, post-Crawford, center cube, trailer on roll, there is a strict switch.

| Trailer away | Roll | Pass after offer | Take after offer | Optimal pair |
|---:|---:|---:|---:|---|
| 32 | .002470301771 | .002469637588 | .003556126473 | roll, pass if offered |
| 33 | .002054578159 | .002055410443 | .002958263535 | double, pass |

Approximations here are for display. [The test](../tests/test_post.py) uses exact comparisons. The board is obtainable by opening 6 and 3 to the trailer, then playing 5 and 2, 4 and 2, 5 and 2 without offering. No hitting is required.

## Certificate, implementation and verification boundary

* [Generator](../src/post_family.py) uses candidate strategies from an exact renewal solver fed rounded rewards. No assumed convergence of the candidate search is needed. A fixed pair is evaluated on five basis vectors, with exact rational elimination of the bar-return equations. The discovery search for the limiting rate uses [a separate loop](../src/post_rate.py).
* [Files](../certs/postfamily/plan) are JSON with XZ-compressed row data. Each table is a positive common hexadecimal denominator and 3,606 vectors of five hexadecimal numerators for awards 1, 2, 3, 4, 6. Tiers are Crawford, center and accepted. Trailer rolls before leader in the file. Within each block, sort by total distance then mover distance, excluding collisions. Repeated policies share files. The name is the first 20 hexadecimal digits of SHA-256 of the decompressed JSON, used only for addressing.
* [Independent verification](../src/check_post_family.py) starts with six ones, recomputes exact scalar prices at each prefix score, generates moves separately in both die orders, recomputes the offer comparison and averages the 30 unequal opening rolls. It uses all 36 ordered dice on regular turns. Scores through five are cross-checked against the earlier finite solver. The tail check verifies the vector identities of every Bellman row and the linear tests of every choice. It also checks that the two proofs agree with the [polynomial](../certs/post1.poly), listed in ascending powers. Its [root bracket](../benchmarks/check-post-rate1.txt) has width \(2^{-152}\). The reciprocal is about 0.832072271336345945632296976381043759. This is a reduced-game rate.
* [Exact query formula](../src/post_query.py) uses \(W_n=M^{n-33}W_{33}\) from score 33 on. The first row of \(M\) is \(h\), and ones sit directly below the diagonal. Each price is a specified rational row times this vector. The default reads the checked [index](../certs/post1.index.xz) and encloses the products by integer multiplication, addition and directed division, retaining unbounded decimal exponents. There are logarithmically many fixed-size matrix products in the score. `--exact` returns hexadecimal rational values, which can have linearly many bits in the score. Use it for modest scores.
* Lean checks the implication from the abstract opening laws to the [recursion bounds](../DoubleSix/Series.lean), [rate inequalities and uniqueness](../DoubleSix/Decay.lean) and [linear test](../DoubleSix/Stationary.lean). The large tables, instantiated linear tests and query arithmetic have a native Python replay. These files have not been reflected into Lean.

For the original one-checker game, three consecutive 6-6 turns force termination. There is no block. The first roller either finishes or travels from the bar to distance 1. The intervening roller cannot land on distance 24 to hit that checker, since the first step of six already brings the mover to at most distance 19. The first roller then finishes. Passes can only end the game sooner and legal takes must be followed by rolling. This gives a uniform three-turn stopping probability of at least 1/36³ even with both players trying to prolong the game.
