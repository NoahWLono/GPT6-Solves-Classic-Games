# Combining two standard match openings

For any positive cube exponent cap \(k\), any \(n,m,s\ge0\) and \(t\ge1\), write \(F_k(n,m)\) for the first player's pre-Crawford opening probability with distances \(n,m\), including the usual saturated terminal conventions. Then
\[
 F_k(n+s,m+t)\ \ge\ \tfrac12 F_k(n,m)F_k(s,t). \tag{1}
\]
The result survives with each of the three factors evaluated at its own sufficient cap. It compares optimal strategies on the actual board. No player needs to announce a split of the match.

## Cube caps

For \(k,l>0\), if \(n\le2^l\) and \(m\le2^k\), then
\[
 F_k(n,m)\le F_l(n,m).
\]
Only the opponent's distance needs to fit in the first cap. Only our own needs to fit in the second. Thus all positive exponent caps sufficient for both scores agree. Use \(F(n,m)=F_{n+m+1}(n,m)\) for the standard game. This convention does not require ever reaching the nominal cap.

## A general comparison

Take two interior openings at scores \((n,m)\) and \((a,b)\) with \(n\le a,\ m\le b\), at caps \(k,l\) respectively. If the caps differ, also impose the preceding two distance conditions. Fix \(C\ge0\). To prove \(CF_k(n,m)\le F_l(a,b)\) it suffices to have, for every positive integer \(j\),
\[
 CF_k(n-j,m)\le F_l(a-j,b),\qquad
 CF_k(n,m-j)\le F_l(a,b-j).
\]
At equal cubes each offer we make in the first game can be matched in the second. Each offer by the opponent in the second can be matched in the first unless the stake \(d\) is already at least \(m\). In that case we can take the extra offer in the second game while the opponent rolls in the first. Since \(m>1\), the opponent owns the first cube, now dead for them. We own the second, at twice the stake. We can ignore all extra rights. On a loss by \(df\) or \(2df\), the smaller game already gives zero. On a win the larger game gives at least its price for winning \(df\), by score monotonicity. Passed offers in the ordinary case are covered by the same two inequalities. The comparison also holds through all dice and checker actions, and hence in the limit by bounded-game stopping.

[Lean](../DoubleSix/ShiftMatch.lean) performs this argument with both players reversed, comparing \(F_l(b,a)\) to \(1-C+C F_k(m,n)\). This reuses the comparison allowing one side's extra offer to be answered by a take. Setting \(C=1,a=n,b=m\) gives the cap theorem by induction. At a Crawford score the offers are disabled and the post-Crawford continuation is independent of any positive cap. [Proof](../DoubleSix/MatchCaps.lean).

## Accommodating Crawford at the intermediate scores

For the post-Crawford sequence \(P_n\), a stronger result holds if \(b\ge t,\ b>1\):
\[
 F_k(n+s,b)\ge P_n F_k(s,t). \tag{2}
\]
Induct on \(n\). At zero use score monotonicity. In the next game, compare against a post-Crawford trailer with awards \(F_k(s,t)P_{n-i}\) on wins by \(i\) and zero on losses. In the real game our opponent may have extra offers. On an extra offer take and forgo further offers. The original trailer never earns more points on the compared win. An extra offer against our simulated own double can also result in a four cube paying \(4f\) against the simulated \(2f\). Every win with \(j\ge i\) has
\[
 F_k(n+s-j,b)\ge F_k(n-i+s,b)\ge P_{n-i} F_k(s,t).
\]
Every loss gives at least zero. The [funding comparison](../DoubleSix/Insurance.lean) implements the paired cube contexts.

To prove (1) use induction on \(n+m\) with \(C=F_k(s,t)/2\). The terminal cases follow from order and nonnegativity. At \(m=1\) use (2) and \(P_n\ge F_k(n,1)\). At \(n=1,m>0\), (2) gives \(F_k(s,t)/2\), enough since \(F_k(1,m)\le1\). These cases include the scores where adding distances changes the Crawford status. In the interior apply the general comparison. Wins beyond \(n\) only improve the larger-game continuation, while a loss of at least \(m\) gives zero in the smaller game. [Lean proof](../DoubleSix/AddMatch.lean).

An immediate consequence is that if \(C_0 A^{-n}L^{-m}\) is an upper bound for \(F(n,m)\) at all positive distances for some positive \(A,L,C_0\), then so is \(2A^{-n}L^{-m}\). Indeed \(F(dn,dm)\ge2(F(n,m)/2)^d\) by induction. Taking \(d\)-th roots and letting \(d\) increase proves the claim. This use of the product bound removes a score-independent prefactor at an arbitrary ray.

```sh
LEAN_NUM_THREADS=1 lake build DoubleSix.AddMatch
```

[Build record](../benchmarks/add-match.txt).
