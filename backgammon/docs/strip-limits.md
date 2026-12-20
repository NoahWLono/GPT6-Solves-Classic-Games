# Eventual play at every fixed opposing score

This result concerns **one original checker per player** with all 24 points, bar, contact, gammons, backgammons, Crawford and redoubling. [Notation and finite bounds](strips.md). Let \(n\) tend to infinity, with the opponent's positive distance \(m\) from winning fixed. Each fixed stake is allowed to stay fixed as well. All conclusions concern optimal play.

* At every live board and roll one policy eventually works for all larger \(n\). At a given \(m\) this holds simultaneously over every cube context reachable from a fresh game. The leader eventually need never double, even on the most favorable board.
* There are exact formulas for the leading coefficient of \(F_m(n)\) and a common linear recursion valid after an initial segment. The degree of the polynomial factor is \(\lfloor(m-1)/2\rfloor\).
* Individual responses to a hypothetical leader offer depend on the parity of \(m\). Some change as late as **780 away** in this limiting policy.

The quantifiers matter. A proof of eventual stability gives no numerical starting score on its own. For \(m\le2\) [the tables already cover every score](series.md). The last strict switch occurs at [173,637 for three-away](third.md) and [134,525 for four-away](fourth.md). For larger \(m\) use the finite bounds for a specified \(n\) unless a separate finite certificate covers that score.

## Computation

```
make check-strips
make reproduce-strips
python3 src/strip_query.py eventual 778 4 22 --leader-rolls --dice 3 1
python3 src/strip_query.py eventual 780 4 22 --leader-rolls
python3 src/strip_query.py eventual 5 25 25 --cube 4 --owner leader --dice 4 2
```

Distances are in **mover, opponent** order at input, and **opponent, mover** order at output. Use 25 for a checker on the bar. On a trailer turn the slash separates the initial action and the leader's optimal reply if offered. On a leader turn the report includes the trailer's response when an offer is legal. Conditional moves are included even when rolling without offering is suboptimal. The game opening always uses the higher roll with the unique legal endpoint. One-away policies with the cube disabled or after Crawford are in the separate [one-away reader](../src/post_query.py).

## Constants and recurrence

Write \(J=\{1,2,3,4,6\}, I=\{2,3,4,6\}\). [The certified opening row](../certs/strip.weights) consists of the probabilities \(h_j\) of a trailer win of size \(j\in J\) and \(b_i\) of a leader win of size \(i\in I\) on the eventual centered profile. The file has a signed award label, then a hexadecimal numerator and denominator. The \(h_j\) are exactly the [one-away stationary weights](series.md), hence \(\sum h_jt^j=1\). Let \(d_j\) denote the analogous winning weights at the Crawford opening with the stable policy. Define

\[
 C=\sum d_j t^j,\qquad \mu=\sum jh_jt^j,\qquad A=b_2/\mu,\qquad B=b_3/b_2 .
\]

| Quantity | Approximation |
|---|---:|
| \(t\) | 1.20181868144 |
| \(C\) | 0.73469852198 |
| \(\mu\) | 2.86536207193 |
| \(b_2\) | 0.01217971703 |
| \(b_3\) | 0.00462962963 |
| \(A\) | 0.00425067294 |
| \(B\) | 0.38010978572 |

For \(m\ge2\) and all sufficiently large \(n\),
\[
 F_m(n)=\sum_{j\in J}h_j F_m(n-j)+\sum_{i\in I} b_i F_{m-i}(n).
\]
For every \(k\ge0\),
\[
 \boxed{\begin{aligned}
 F_{2k+1}(n)&\sim C\,\frac{(An)^k}{k!}\, P_n,\\
 F_{2k+2}(n)&\sim (1+kBC)\,\frac{(An)^k}{k!}\, P_n .
 \end{aligned}}
\]
Here \(P_n\sim K t^{-n}\) with \(K>0\). The proof goes in three steps. First obtain local ratios without any claim about a stationary policy. Then verify stability at each score using those ratios and the smaller-score constants. Finally compute the next constant.

## 1. Neighboring scores

Let \(q=\lfloor(m-1)/2\rfloor\). The claim for \(m\le2\) follows from the earlier certificate. Indeed the recurrence for \(t^nP_n\) has nonnegative weights \(h_j t^j\) with total one, positive first and last coefficients, hence a primitive stochastic companion matrix. The limit \(K>0\) follows by convergence of its powers and the known positive lower bound. The same limit calculation gives \(C_n/P_n\to C\).

For \(m\ge3\),
\[
 x_n=t^n F_m(n)/(n+1)^q
\]
lies between fixed positive constants \(l,u\) for all large \(n\), by the matching polynomial degrees in the [finite bounds](strips.md). Put \(v_j=x_{n-j}\) for \(1\le j\le12\), \(L=\min v_j,\ U=\max v_j\). There is a fixed \(\delta\in(0,1]\) such that
\[
 L+\delta(v_1-L)-O(1/n)\le x_n
 \le U-\delta(U-v_1)+O(1/n).
\]

For the lower comparison fix the trailer at the exponential root, accepting and simulating through all extra offers as in the [security comparison](strips.md#security-comparisons). Drop the payoff of losses. The minimizing opponent can use a pure positional strategy in the augmented game that records both real and simulated cube rights. This is a finite uniformly stopping decision problem. For all large \(n\) the same finite list of replies suffices, since a real stake above four cannot arise with this trailer strategy. Each reply gives a nonnegative linear form in the \(v_j\), with coefficients \(c_j\) equal to the rational probabilities of real trailer awards \(j\), multiplied by \(t^j\). Replacing \(((n-j+1)/(n+1))^q\) by one costs only \(O(1/n)\), uniformly over the list.

Every form has mass \(\sigma=\sum c_j\ge1\) by simulated security. If \(\sigma=1\), every positive-probability winning history must pay the same real and simulated award, since a strict increase at \(t>1\) would raise the mass. In particular \(c_j=0\) for \(j>6\). Subtracting the certified root polynomial and dividing by \(t\) leaves a polynomial of degree at most five. As [the parameter has degree six](stability.md), \(c_j=h_jt^j\) in this case. In particular \(c_1>0\). For the upper comparison fix the root leader and never offer voluntarily. Now awards are at most six, all masses are at most one, and at equality the same argument applies. Every loss on the board takes at least two points off \(m\), so the discarded contribution for this upper comparison is \(O(1/n)\) by the polynomial upper bound.

At mass one the first coefficient supplies the displacement from either endpoint. At other masses the slack is at least \(l|\sigma-1|\), which pays for a positive fraction of any displacement up to \(u\). Take a common fraction over the two finite lists. This proves the displayed inequality.

During the next twelve updates the original endpoints remain bounds up to \(O(1/n)\), since the per-step errors add. Retaining \(\delta\) of the last displacement at each update gives a width at most
\[
 (1-\delta^{12})(U-L)+O(1/n)
\]
after one block. Taking the upper limit over blocks gives zero, and intermediate widths tend to zero as well. Telescoping for any fixed lag \(s\) and using \(l>0\) proves
\[
 F_m(n-s)/F_m(n)\longrightarrow t^s .
\]
Neither global convergence of \(x_n\) nor a one-step monotonicity claim was used here.

## 2. A finite family of charts

For each unit \(c=1,2,4,\ldots\) consider two contexts. In the lower one only the trailer offers, from a centered unit at one or a trailer-owned cube at \(c>1\). On acceptance the upper context has stake \(2c\) owned by the leader. For now the leader never makes an offer. Store the probabilities of all nine awards, in units of \(c\). A trailer pass victory gives \(+1\). The four board factors in either direction are 2, 3, 4 and 6.

[Generation](../src/strip_profiles.py) solves the bar-return systems for nine indicator vectors at a candidate policy. [Independent replay](../src/check_strip_profiles.py) enumerates legal moves, both orders, opening rolls and conditional actions. It checks exact probabilities and the vector equalities for all selected moves by integer arithmetic. The [seven files](../certs/profiles) cover 16,828 pre-roll rows. Each XZ-compressed JSON file stores one positive hexadecimal scale and rows of nine hexadecimal integers in the above order. Sort by context, then roller (trailer first), then total distance, then mover distance. The probability vectors sum to one. They include the losing coefficients even though those vanish at the limiting price.

For trailer wins use \((t^c)^j\) and for losses use zero. Every comparison here is either strict or an identity in **all nine** coefficients. At \(c=4,8\) there are even identities among distinct live successors. For \(c\le32\) use the rational bracket for \(t\) raised to \(c\) and rounded outwards. For \(c\ge64\) one chart works for the entire ray \(t^c\ge128733\). Each signed polynomial is checked by Horner's method at 128733 with nonnegative intermediate results and a positive final value, so the sign persists for larger arguments. [Replay log](../benchmarks/check-profiles.txt).

Substitute actual continuations and divide by \(F_m(n)\). For fixed \(c,m\), win prices tend to \(t^{cj}\) by step 1. Board losses cost at least two and converge to zero after normalization. Every strict test therefore persists for large enough \(n\), and every coefficientwise tie remains exact. It remains to establish the extra leader decisions suppressed by these charts.

**Leader decisions with at least one chance for the trailer.** Whenever the leader rolls at distance greater than three, the normalized price in either context has strictly positive limit, checked on the charts. If the leader owns \(c\ge2\), the displayed price is the dead price at \(c\). After a leader offer the trailer can accept and never offer again. This at least multiplies the limiting dead price by \(t^c\), since every trailer award increases by at least \(c\). This is strictly worse for the minimizing leader.

For a centered leader offer write \(V\) for the centered limit, \(D\) for the dead-two limit and \(T\) for the trailer-owned two limit. At a trailer turn,
\[
 V\le D,\qquad V\le D/t+t-1,\qquad T\ge D,\qquad
 T\ge\min(t^2,t^2 D).
\]
The first inequality follows by accepting all trailer offers and dominating the unit awards by dead-two awards. For the second, an undoubled win \(t^f\) is at most \(t^{2f}/t\), and a trailer offer receives \(\min(t,D)\le D/t+t-1\). The affine majorant respects all chance and checker operations by monotonicity and uniform stopping. The trailer can keep a two cube or immediately offer to four, giving the last two bounds. In particular \(T>V\) for \(D>0\). Use the second inequality when \(D>t\) and the last when \(0<D\le t\).

On a leader roll at center, compare rolling at one with the forced roll after a take to two. At each live successor the preceding comparison is strict, since the trailer is on roll with positive dead price. A terminal leader victory gives zero for both. Finite minimization preserves the weak comparison, strictly so on each roll with positive centered value. Thus the leader strictly prefers rolling at any board of positive centered limit.

**Certain leader victory.** At leader distance at most three, every roll wins. The factor \(f\) is three when the trailer is at least 19 away on the board, and two otherwise. A hit of a closer checker is impossible. At stake \(c\) the prices for roll, pass and take after a leader offer are respectively
\[
 F_{m-cf}(n),\quad F_{m-c}(n),\quad F_{m-2cf}(n).
\]
If the offer is legal, \(m>c\). By induction on \(m\), the middle price is eventually strictly largest. Indeed smaller positive scores have smaller leading degree, or at equal degree the odd score has coefficient \(C<1\) times the common factor while the even score has coefficient at least one times that factor. Nonpositive scores have price zero. The leader rolls and the trailer would pass. This completes the verification of leader offers and proves the opening recurrence at this \(m\) by uniqueness of the bounded game. The base \(m=2\) also has direct finite verification.

## 3. The coefficients

Write \(F_m(n)\sim a_m n^q P_n\). To prove and compute the next such asymptotic, multiply the recurrence by \(t^n\). Its homogeneous part has the primitive companion from step 1. The forcing from lower scores is asymptotic to
\[
 K n^{q-1}\big(b_2 a_{m-2}+\mathbf 1_{m\ {\rm even}} b_3 a_{m-3}\big).
\]
Here \(q\ge1\), and \(a_i=0\) for nonpositive \(i\). All other losses have smaller degree. The impulse response at lag \(r\) is the coefficient of \(z^r\) in
\[
 \frac{1}{1-\sum h_j t^j z^j}.
\]
Its simple pole at one has principal term \(1/(\mu(1-z))\). There are no other poles of modulus at most one by the triangle inequality and the positive first coefficient. Thus its coefficients equal \(1/\mu\) plus a geometrically decreasing error. A fixed initial segment contributes only a bounded term. Summing the forcing, using \(\sum_{i\le n}i^{q-1}\sim n^q/q\), gives
\[
 q\mu a_m=b_2 a_{m-2}+\mathbf 1_{m\ {\rm even}} b_3 a_{m-3}.
\]
This both establishes the induction hypothesis for the next score and gives the stated formulas from \(a_1=C,\ a_2=1\).

## Off-path response thresholds

At a positive board, the trailer takes a legal offer from \(c\ge2\) eventually since the pass price has lower degree. The same holds at the center for odd \(m\). At the center for \(m=2k+2\), the limiting pass price in units of \(F_m(n)\) is \(C/(1+kBC)\). Write \(T(s)\) for the trailer-owned two price at that board with the leader rolling. Take exactly when
\[
 k>(1/T(s)-1/C)/B.
\]
[Exact bracket arithmetic](../src/strip_constants.py) separates these thresholds from every nonnegative integer on the 529 positive boards. Of all 601 boards, 376 always take in this limiting even-score family, 72 never take and 153 change. The last change is from pass at 778 to take at 780 with the leader on 4 and trailer on 22 or 23. [Threshold table](../certs/strip.csv) and [margins](../benchmarks/strip-constants.txt). For each fixed \(m\) this describes the tail in \(n\). The threshold in \(m\) itself is an exact integer.

## Effective finite certificates

Let \(S\) denote a backward score shift and \(D=1-\sum h_j S^j\). By induction \(D^{q+1}F_m=0\) eventually. Thus every fixed chart price and action difference is eventually a linear recurrence with a known annihilating polynomial. For a finite certification search, choose a cutoff, solve the prefix exactly, extend by the proposed recurrence and verify all comparisons a finite distance into the extension. For a nonidentity signed comparison \(w\) of degree \(r\), verify six consecutive nonnegative values of each \(D^i w\) through \(i=r\), in a region where \(D^{r+1}w=0\). First propagate \(D^r w\) using the nonnegative recurrence. Then work down, since
\[
 D^i w(n)=\sum h_j D^i w(n-j)+D^{i+1}w(n).
\]
All earlier comparisons, including the lag overlap, are checked individually. Exact zeros need only their identities.

For the comparisons above one can use the largest degree among terms present after removing zero coefficients and nonpositive scores. Positive normalized limits, the separated response thresholds, and the direct comparison at certain victories guarantee strict leading signs. The primitive pole argument gives a positive leading term also after each application of \(D\) through that degree, since on \(n^r t^{-n}\) it lowers the degree with factor \(r\mu\). Thus doubling the trial cutoff and the verification length eventually succeeds for each fixed \(m\). This is an existence and termination argument. Practical certificates are still required for concrete thresholds. The proof of this page is analytic with exact numerical subclaims replayed in Python. The general limiting argument has not been ported in full to Lean.
