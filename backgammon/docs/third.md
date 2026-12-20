# Complete three-away play with one original checker

Use the full 24-point board with one checker per side, starting on 24. The bar and contact remain active. Every board win is a gammon or a backgammon. Let the first side need \(n\ge2\) points, the second side three, with Crawford still available. All probabilities here favor the first side, called the trailer even at \(n=2\). The [one-away and two-away results](series.md) supply the smaller score layers. This is a reduced variant. The three-away policies here do not apply to fifteen-checker play.

## Complete domain

There are 601 live distance pairs in each orientation, including bars. From the fresh center the possible cube contexts in this score layer are as follows.

| Reader tier | Stake | Rights | First covered \(n\) |
|---|---:|---|---:|
| `center` | 1 | Both players may offer | 2 |
| `two-L` | 2 | Leader owns, may offer | 2 |
| `two-T` | 2 | Trailer owns, may offer if \(n>2\) | 2 |
| `four-T` | 4 | Trailer owns, may offer if \(n>4\) | 2 |
| `four-L` | 4 | Leader owns, already enough to win | 3 |
| `eight-L` | 8 | Leader owns, already enough to win | 5 |

After any take the offerer rolls. The new owner first has the opportunity to redouble on the following turn. At the opening the higher of two unequal dice plays both numbers. There is one endpoint per opening roll. Cube-free and conditional moves on later turns are part of the certificate, even after declining a profitable double.

Write \(G_n=F_3(n)\), \(G_0=1,\ G_1=1-C_3\). For a single game the relevant boundary values consist of
\[
 G_{n-j},\quad j\in\{1,2,3,4,6,8,12,16,24\},\qquad
 P_n,\qquad C_n .
\]
A winning gain at least \(n\) gives one. A one-point loss by pass gives \(F_2(n)=P_n\). A two-point loss gives \(F_1(n)=C_n\) for the next Crawford game. Every larger loss ends the match. No independence assumption is made about play within a game.

## Trace and replay

[The C++ proposer](../src/three.cpp) uses an 80-bit fractional grid after rescaling score \(n\) by \(r^n\), where \(r\) is a positive rational taken from the one-away root bracket. This keeps the numbers manageable. It extrapolates the last two estimates and uses ordered Bellman updates. Its tolerance, choice of ties and stopping criterion have no role in the proof.

[The action trace](../certs/three.plan) starts with a version and final finite score. Each subsequent line starts with a score, then lists bits to flip relative to the preceding strategy. The initial bits are zero. Positions use ascending total distance then mover distance, with 25 denoting the bar. Interleave the two rollers, trailer first. Within each of the six contexts in table order, each of 1,202 rows has 23 bits. The first 21 select among the lexicographically sorted legal endpoints in opponent-mover order, with rolls sorted as \(1\le d\le e\le6\). The last two select offer and take respectively. Unavailable bits must stay zero. The last line reads `end`.

[Independent verification](../src/check_three.py) builds the cube tree from the scores, generates the legal endpoints in both die orders, and checks each constant strategy on every covered score. The probabilities of the eleven types of positive-value continuation are kept as separate rational columns. No values from the proposal are read. In descending cube order do the following.

1. End an expansion at a checker win, a prescribed offer with response, or a return of the next roller to the bar. An accepted offer uses the already computed higher cube chart. Every remaining edge strictly decreases total distance.
2. [Solve the 50 equations](../src/award_rows.py) indexed by roller and the other checker's distance when the roller is on the bar. The elimination need only supply candidates. Reconstruct all conditional rolls and check exact substitution at the 50 bar rows. Probabilities are nonnegative with sum at most one. A missing part of the mass represents a match loss.
3. In this substitution a common positive denominator \(D\) permits packing the integers in lanes of width `D.bit_length()+7`. A 36-term sum has every digit at most \(36D\), below the lane base. Each proposed quotient has mass at most \(D\), and its product by 36 is checked exactly. Equality of the packed integers therefore proves each coefficient equation. Signed differences are unpacked after adding \(D\) to every lane so that subtraction cannot borrow.
4. For every alternative record its signed difference from the selected action, using the maximizing sign for trailer choices and minimizing sign for leader choices. Include all checker, offer and reply comparisons. The result is a list of linear inequalities in the eleven awards. Coefficientwise identities hold automatically.

These checks suffice for arbitrary unilateral deviations by [uniform stopping](series.md#certificate-implementation-and-verification-boundary). No division by an assumed policy success probability is involved.

## Enclosing the entire finite prefix

Fix \(r>0\) as above and normalize \(G_i,P_i,C_i\) by \(r^i\). The boundary routines use integer enclosures on a \(2^{-192}\) grid. Only nonnegative products and sums occur when computing new opening values. For example the normalized input for \(G_{n-j}\) is \(r^j(r^{n-j}G_{n-j})\). The multiplier and the parenthesized quantity are rounded both ways before multiplication. All resulting prices have normalized width at most \(148257561/2^{192}\).

A signed test may have large cancellations. Divide all its arguments by the same strictly positive anchor \(r^{n-1}G_{n-1}\) and enclose the coordinates over a block of at most 4,096 consecutive scores with the same proposals. Test the least corner for each signed form. Split an unresolved block and repeat just its unsettled tests. At individual early scores fall back to exact rationals if necessary. The 1,977 such tests were all ties. This verifies 380 policy intervals using 556 context solves and 3,872 box checks, with all available rights included. The procedure solves equations for the candidate before testing deviations. Even during a long proposed interval it can use its own previous values, since success on the entire interval proves optimality by induction. A rejection would invalidate the result.

## An infinite extension and a sharp threshold

From \(N=173637\) through score 176000 the trace is constant, with opening row
\[
 G_n=\sum_{j=1}^6 h_jG_{n-j}+b_2 C_n,\qquad b_2>0 .
\]
The verifier checks the exact coefficients against the one-away \(h\), including its zero fifth entry. A leader pass worth one never occurs on this opening profile. A two-point loss occurs with probability about 0.01217971703. Define the backward shift \(Sx(n)=x(n-1)\) and \(D=1-\sum_{j=1}^6 h_j S^j\). For each signed test
\[
 w(n)=\sum_{j>0} z_j G_{n-j}+u P_n+v C_n
\]
the one-away convolution gives \(DP=DC=0\) at the relevant scores. Thus for \(n\ge N+24\), assuming the proposed recurrence at the earlier scores,
\[
 Dw(n)= b_2\sum_{j>0} z_j C_{n-j}.
\]
The sum on the right is itself a solution of the homogeneous recurrence. Its sign is checked separately by replacing the winning coordinates in every comparison with Crawford prices and putting both losing coordinates at zero. On scores 175995 through 176000 **both** \(w\ge0\) and this second test hold for every decision. The right side stays nonnegative by the nonnegative recurrence. Therefore \(w(n)=\sum h_jw(n-j)+Dw(n)\ge0\) at the next score, which proves the policy and the opening recurrence there. This continues indefinitely. [Lean proves the induction](../DoubleSix/Forced.lean) for any family of tests at arbitrary positive lags. The certificate instantiation uses Python.

The shared policy threshold is **exactly 173,637** for these board and cube contexts. A reachable position has a strict counterexample at the preceding score. From the opening, play 6 and 3 for the trailer, then 5 and 2, 4 and 2, 5 and 2 without doubling. The trailer is on 9, the leader on 10, trailer on roll.

| Trailer away | Roll | Double, leader passes | Optimal action |
|---:|---:|---:|---|
| 173636 | 485.6760515892 | 485.6760512531 | Roll |
| 173637 | 485.6788188977 | 485.6788190446 | Double |

The entries are trailer match-winning probabilities multiplied by \(r^n\), rounded for display. The [strict inequalities](../benchmarks/three-witness.txt) use directed bounds, as does the proof that the leader passes on both sides of the switch. There are also late reversals in leader strategy. At leader distance 4 with the trailer on 17, the leader doubles at 30087 and rolls at 30088. With the trailer on 22, the response to a hypothetical leader double switches from pass at 45960 to take at 45961.

## Query and reproduction

```
make check-third
make reproduce-third
python3 src/third_query.py 173636 --board 9 10 --dice 2 1
python3 src/third_query.py 173637 --board 9 10 --dice 2 1
python3 src/third_query.py 45961 --leader-rolls --board 4 22
python3 src/third_query.py 1000000
python3 src/third_query.py 10000000000000000000000 --tier four-T --board 25 25 --dice 3 4
```

Use \(n\ge2\). For \(n=1\) exchange players and use [the one-away reader](series.md) with the correct Crawford status. Distances are in mover-opponent order at input, opponent-mover order at output. Zero at output indicates a bear-off. The [decision and value reader](../src/third_query.py) replays the relevant context for a board query. [Examples](../benchmarks/third-query.txt).

The optional [index](../certs/third.index.xz) stores a version line, precision and entry count, then hexadecimal numerator-denominator pairs for \(r,b_2,h_1,\ldots,h_6,d_1,\ldots,d_6\). The \(d_j\) satisfy \(C_n=\sum d_jP_{n-j}\) in the stationary region. Tables for normalized \(P,C,G\) follow in that order, starting at index zero. For each 20-byte little-endian integer \(z\) the enclosed quantity lies between \(z/2^{144}\) and \((z+2)/2^{144}\). The verifier regenerates and compares this index. Beyond the stored scores, the query uses a 12-dimensional nonnegative matrix for the last six \(G\) and \(P\) values. Binary powering reaches 24 before the target. Rolling those final steps forward gives all lagged inputs. Integer decimal enclosures provide up to 40 requested significant digits with arbitrary-size exponents. The displayed endpoints give the guaranteed precision in a particular query.

The exact rational value is also specified without rounding by the policy, the bar equations and the recurrences for the boundary awards. Its numerator and denominator need not have compact decimal expansions. [Generation](../benchmarks/three.txt), [independent replay](../benchmarks/check-three.txt), [reader tests](../benchmarks/third-test.txt) and [full verification target](../benchmarks/check-third.txt).
