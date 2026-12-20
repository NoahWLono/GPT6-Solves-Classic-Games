# Certificates for fresh standard matches

Let \(F(n,m)\) be the probability that the first player wins the match, starting a new game on the ordinary fifteen-checker board with \(n,m\) points to go and Crawford unused. Each result holds for any **common** positive cube exponent cap, in particular one high enough for it never to bind. The notation suppresses the cap. Use \(F(0,m)=1\), \(F(n,0)=0\) for \(n>0\), and saturating subtraction. The entry at \((0,0)\) is a convention. No legal play reaches it.

[Lean](../DoubleSix/ScoreTable.lean) checks the endpoint integers through 25-away directly in its kernel. The [larger certificate](../certs/envelope251.txt.xz) through 251-away has [independent integer replay](../benchmarks/score251.txt) only. Selected outward roundings follow. These are **intervals for optimal play**. They do not supply optimal checker policies.

| First away | Other away | Lower | Upper | Replay |
|---:|---:|---:|---:|---|
| 5 | 2 | 0.09375 | 0.5 | Lean |
| 10 | 1 | 0.0009765625 | 0.125 | Lean |
| 15 | 14 | 0.27447271 | 0.5 | Lean |
| 17 | 2 | 0.00006866455 | 0.14520988 | Lean |
| 21 | 8 | 0.00488795 | 0.43476554 | Lean |
| 25 | 7 | 0.000361476 | 0.34789278 | Lean |
| 50 | 48 | 0.25680813 | 0.5 | Integer |
| 101 | 50 | 0.00000933905 | 0.49707727 | Integer |
| 251 | 250 | 0.36039838 | 0.5 | Integer |

At 17-away against two-away the exact dyadic endpoints in the Lean input are \(9/131072\) and \(5752355658645941145236661183/2^{95}\). To get an upper bound subtract the transposed lower bound from one. Equal scores give \(1/2\) by symmetry.

## Order of scores

[Monotonicity theorem](../DoubleSix/MonotoneScore.lean). For \(k>0\) and \(m>0\),
\[
 F(n+1,m)\le F(n,m).
\]
Exchanging the players gives \(F(n,m)\le F(n,m+1)\) for \(n>0\). This needs an argument because a better score may remove an offer.

Induct on the sum of the distances. With \(n,m>1\), compare the two games with identical checker configurations and cube histories. Terminal awards preserve the order by induction. The minimizing player always has the same offers. A maximizing offer confined to the worse game requires the stake to be precisely \(n\). It must be owned by the first player since \(n>1\). To bound that offer above one may treat it as taken. Compare the resulting opponent-owned \(2n\) cube with the original \(n\) cube on the better side. Either win now finishes the match. A loss is weakly worse at \(2n\), and only the opponent in the worse game can offer. This relation is preserved at all checker decisions and averages. [Comparison of iterates and their limits](../DoubleSix/Twin.lean).

If \(m=1\), compare the Crawford prizes using the monotonicity of the post-Crawford prices \(P_i\). For \(n=1\), exchange the players and use \(F(m,1)\le P_m\le F(m,2)\), from the [Crawford](../DoubleSix/Contest.lean) and [live-game](../DoubleSix/ScoreFloor.lean) comparisons. Also, every Crawford win pays between one and three. This sharpens the previous boundary estimates to
\[
 2^{-n}\ \le\ F(n,1)\ \le\ \frac12 P_{(n-3)_+}
 \ \le\ 2^{-1-\lceil (n-3)_+/6\rceil}.
\]
[Formal boundary result](../DoubleSix/CrawfordRange.lean).

## Matching awards

[Reflection theorem](../DoubleSix/ScorePair.lean). For \(n\ge m>1\),
\[
 2 F(n,m)\ \ge\
 \min_{a\ge0,\ f\in\{1,2,3\}}
 \big\{F(n-2^a f,m)+F(n,m-2^a f)\big\}.
\]
All awards at least \(n\) give sum one. Thus only logarithmically many point values need inspection.

To prove this, let \(z\) be a common lower bound on the sums. Compare the game at \((m,n)\), with an additive change of units \(z-1\) in first-player probability, to \((n,m)\) with ordinary units. At every terminal reward or passed double, player exchange and the assumed sum inequality imply the required comparison. The maximizing offers on the left are contained in those on the right. The minimizing offers on the right are contained in those on the left. Use equal cube histories after takes. Convergence of finite iterates gives \(F(m,n)+z-1\le F(n,m)\), as claimed. There is no independence hypothesis on actual game winners or awards.

### General numerical corollary

Let \(G(n,m)\) be the chance of winning a series of fair single-point games at the same scores. Then for all positive distances,
\[
 \boxed{\quad \frac{G(n,m)}2 \le F(n,m) \le \frac{1+G(n,m)}2.\quad}
\]
For \(n\ge m\) the upper bound can be replaced with \(1/2\). [Lean proof](../DoubleSix/EqualSteps.lean) and [numerator recurrence](../DoubleSix/FairCount.lean).

For each positive integer \(j\), consider
\[
 D(n,m)=G(n-j,m)+G(n,m-j)-2G(n,m).
\]
On \(n=m>0\) this is zero by symmetry. On \(m=0\) it is nonnegative. When \(0<m\le n\le j\) use \(2G(n,m)\le1\). On the remaining interior \(n>m>0,\ n>j\) it is the average of its two predecessors. In the term with \(m\le j\), the second series is just zero, which also obeys that recurrence. Hence \(D\ge0\) throughout the trailing region. Now induct on the score sum. At \(n\le m\) use score monotonicity, and at \(m=1\) the Crawford lower bound. Else the reflected award sums are at least half the corresponding sums for \(G\), hence at least \(G(n,m)\). Exchanging the players gives the other side.

This argument keeps the full number of single-point failures in the lower bound. It can improve the earlier [six-point comparison](point-prices.md) exponentially on sequences of score pairs. At \(n=m+1\) the new lower bound tends to \(1/4\) by the central binomial estimate, while \(R_{1/2}(n,\lceil m/6\rceil)\) tends to zero exponentially.

## Comparing a roll with both replies

Scale probabilities by a positive integer \(S\). At an interior score, let \(V\) denote a certified table of scaled lower bounds on all smaller scores. Write
\[
 W_c=V(n-c,m),\quad L_c=V(n,m-3c),\qquad D=V(n,m-1).
\]
For \(0\le A\le B,\ B>0\), choose integers \(X\ge Y\ge0\) satisfying
\[
 X\le W_1,\quad Y\le L_1,\quad
 BX\le(B-A)D+A W_2,\quad BY\le(B-A)D+A L_2.
\]
Require \(X=Y\) when \(A=0\). Then \(2SF(n,m)\ge X+Y\).

Use the fair game that pays one for a win and zero otherwise. In centered play use units \(u(t)=(X-Y)t+Y\) and forgo the first player's offers. When the second player offers, let \(d=SF(n,m-1)\) be the actual pass price. With \(A>0\), switch on a take to \(w(t)=(Bu(t)-(B-A)d)/A\). This is nondecreasing, and the better pure response suffices because \(u(t)\le\max(d,w(t))\). The first player now retains the cube. In either ownership state all terminal prices dominate their images by monotonicity and the four inequalities. If \(A=0\), simply pass. [Cube comparison](../DoubleSix/Hedge.lean) and [arithmetic](../DoubleSix/Mixture.lean). For a search, test the two endpoints and intersections of the clipped affine terms as functions of \(A/B\). Rounding down gives a feasible proposal. No optimality of the rounded search is needed.

## Check and reproduce

```sh
make score-table
lake build DoubleSix.ScoreTable DoubleSix.EqualSteps
python3 src/match_bounds.py 17 2 --combine --exact
python3 src/envelope.py 17 2
python3 src/envelope.py 251 --bits 512 --book build/envelope251.txt
xz -dc certs/envelope251.txt.xz | cmp build/envelope251.txt -
python3 src/check_envelope.py build/envelope251.txt
```

A text header `DS-envelope-v1 N B` gives maximum distance \(N\) and \(S=2^B\). Next come lines for \(n=0,\ldots,N\), each containing \(N+1\) whitespace-delimited claims for increasing \(m\). Each is a lower numerator \(V\) alone or a tuple `V,X,Y,A,B` separated by commas. A positive final component means an affine claim. With final component zero, positive \(A\) gives the number of exponents in a reflection claim, checking \(0\le a<A\) and \(n\le2^A\). Other claims use boundary, score-order or zero bounds. [Formal checker and soundness](../DoubleSix/Envelope.lean). [Independent reader](../src/check_envelope.py). [Corruption tests](../tests/test_envelope.py).

Generation and replay take \(O(N^2 \log(2N))\) integer operations on a square and \(O(N^2)\) working integers. Cross-products can need twice the chosen fractional width plus a constant. Budget for 251 at 512 bits was a few seconds, under 200 MB memory and 50 MB output. [Measured](../benchmarks/score251.txt) generation used 1.085 s, replay 0.544 s, peaks below 34 MiB. For very large scores use the closed-form reader. Its optional price interval remains a hypothesis. Using a fixed fractional width can give zero lower bounds far from the diagonal.
