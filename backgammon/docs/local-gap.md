# When can two local cube prices coexist?

The [pass elimination](pass-block.md) freezes the value of every turn that moves at least one checker. This leaves a pair of equations for the two rollers at one physical board. Here we prove a sharper test. It applies to the moving prices of **any one real solution** of the standard normalized equations, even a solution that is neither extremal nor symmetric under exchanging names.

* Only three ordered pairs of blocked-face counts can give multiple solutions of the frozen equations. Both players must be on the bar. The counts are (4,5), (5,4) or (5,5).
* The frozen equations then have at most three different pairs of owned prices. A continuum is impossible.
* Any positive local spread bounds the full game's security gap from below. The bound holds at the roller-owned cube and the ordinary centered cube. A related positive bound applies at opponent ownership.
* The test needs only lower and upper bounds on four moving prices, with no centered inputs.

The converse from a full gap to local multiplicity is unproved. Longer cycles pass through different boards. As of this calculation no positive gap has been certified on the standard board.

## A scalar test

Use [the notation for one physical board](pass-block.md#the-six-prices-on-one-physical-board). The original four exit contributions \(m,n,M,N\) contain the probabilities of moving. Both players use their own signs, so inputs for player 1 come from **negating** the corresponding quantities in the given named-player vector. Write \(p,q\) for the two probabilities of an empty turn. Put
\[
 u=(n-pM)/(1-pq),\quad v=(N-qm)/(1-pq),\quad
 f(y)=\max\{u,\min(1,2(m-py))\}.
\]
Define g by switching the players. Then \(Y=g(X),X=f(Y)\), and
\[
 X=[h+t X]_a^b,\qquad
 a=f(\max(v,1)),\quad b=f(v),\quad h=2m-4pM,\quad t=4pq .
\]
The exact test for multiplicity is
\[
                  a<b,\qquad t\ge1,\qquad h+t a\le a,\qquad b\le h+t b .
\]
Indeed, if two roots x<z exist then \(x<b\) implies \(h+t x\le x\), while \(a<z\) implies \(z\le h+t z\). Thus the slope is at least one and both endpoint inequalities follow. Conversely, the endpoint inequalities make both endpoints roots. **The spread is exactly b−a.** At slope one multiple roots require \(h=0\), making the whole interval a root set. At greater slope only the two endpoints and possibly \(h/(1-t)\) can qualify. Y is determined by X. The other owned values and centered values follow by substitution.

[Scalar derivation](../DoubleSix/ConeFixed.lean) · [equivalence and spread](../DoubleSix/ConeSplit.lean)

## Reducing the candidate set

In a single real solution, having the cube weakly helps its owner at every nonempty checker roll. This follows by applying the [ownership comparison](obstruction.md) to the same legal move, then taking the two extrema. It gives \(m\le n,\ M\le N\). Define \(d=m-pv=(m-pN)/(1-pq)\). One has \(d\le u\). With two roots, \(u\le a<b\), hence
\[
                0<u<1,\qquad u<2d,\qquad
                p(2N-M)<2m-n .
\]
The other orientation has the corresponding inequalities with \(q\) and v. In particular \(m>pN,\ M>qn\) and both m and M are positive. This excludes every case with six blocked faces for either roller. It also proves \(b-a\le\min(1-u,u)\le 1/2\).

The [difference lemma](pass-block.md#when-can-local-roots-be-ambiguous) excludes all cases with a free bar. Among the remaining possibilities the two blocked counts are at most five and their product must reach eighteen. This yields just the three stated pairs, of slopes \(100/81\) or \(625/324\). In particular **the unit-slope cases disappear** for real game data. The unconditional formulas for numerical sweeps still handle them, since arbitrary provisional prices need not yet be game prices.

| Counts | Static live boards | Satisfy the necessary previous-entry condition |
|---|---:|---:|
| 4,5 | 125,029,628,190 | 55,715,895,630 |
| 5,4 | 125,029,628,190 | 55,715,895,630 |
| 5,5 | 2,536,360,776 | 743,320,800 |
| Total | 252,595,617,156 | 112,175,112,060 |

The counts are from the [external two-way census](../benchmarks/static-count.txt). They describe candidate **shapes** before testing the actual prices. Passing the previous-entry condition alone does not establish opening reachability.

[Price restrictions](../DoubleSix/ConePrices.lean) · [ordered exits](../DoubleSix/ConeRoll.lean) · [standard-board theorem](../DoubleSix/ConeBoard.lean) · [half-stake bound](../DoubleSix/ConeCenter.lean)

## From a local calculation to a global obstruction

Fix one full solution x of either ordinary or Jacoby play. In permanent signs let H be the greatest solution, L the least solution and U the simultaneous local elimination selecting the greatest local solution in each block. Then \(L\le x\le H\) and \(U(x)\le U(H)=H\). Apply the same argument after exchanging the names and negating. In the chosen block of x, this latter calculation selects the **smallest** local root for the original first player and bounds it from below by L. This proves the roller-owned gap at the first orientation is at least \(b-a\). With opposite orientation spread w, the first orientation's opponent-owned gap is at least \(p w\) by \(A=m-pY\). The same results hold on exchanging the two orientations.

When roots differ, the higher local X strictly exceeds u and so must equal the offer value. The ordinary centered upper price can use that same offer. Its lower price is at most the lower roller-owned price by the [settlement theorem](center-recovery.md). Its gap is therefore also at least \(b-a\). This last comparison uses ordinary scoring at center.

For interval inputs, let \(H_0(s,t)\) and \(L_0(s,t)\) be the maximum and minimum local X with first-side moving data s and second-side data t. Both functions increase weakly with s and decrease weakly with t, even when a root appears or disappears. From two rectangles with lower and upper corners \(s_-,s_+\) and \(t_-,t_+\) compute
\[
       H_0(s_-,t_+) - L_0(s_+,t_-).
\]
A strictly positive result proves separation for every full solution whose data fall in the rectangles. One such solution suffices for the global claim. The bounds may come from separate arguments if they refer to the **same** solution.

[Full extremal comparison](../DoubleSix/ConeExtrema.lean) · [center transfer](../DoubleSix/ConeCenter.lean) · [two-corner test](../DoubleSix/ConeIntervals.lean)

## Reproduction

The [rational reader](../src/local_gap.py) takes the two numbers of blocked faces, then four means **conditional on moving** in the order \(m,n,M,N\). It inserts the moving probabilities itself. Input a rational, decimal or interval `lo..hi`. Use zero if there are no moving dice. Here are synthetic examples, with no proposed identification with a particular backgammon board.

```sh
python3 src/local_gap.py 4 5 69/100 69/100 31/20 31/20
python3 src/local_gap.py 4 5 0.685..0.695 0.685..0.695 1.545..1.555 1.545..1.555
make test-local
lake build DoubleSix.ConeIntervals
```

The first input has three pairs, \((1/4,3/5)\), \((61/190,381/760)\) and \((1/2,3/10)\). The interval input leaves spreads at least 47/200 and 57/200. The [independent test](../tests/test_local_gap.py) solves the nine possible pairs of affine roll, pass and take equations directly and checks both original Bellman identities. The [synthetic census](../benchmarks/local-price-test.txt) tests every ordered count pair, scanning a small quarter-stake grid with either zero or one-quarter ownership premium where available. A synthetic local spread does not prove that its inputs occur anywhere in the full game.
