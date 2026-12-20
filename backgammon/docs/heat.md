# A rational response coefficient for capped matches

Let the largest allowed cube be \(2^k\), including \(k=0\) for no doubles, and put \(D=3\cdot 2^k\). Keep all fifteen checkers and all twenty-four points. At a fresh opening with both scores more than \(D\) away, the set of legal moves and cube actions in this game is independent of the scores. Write \(H_k(P)\) for its value to player zero with arbitrary prizes \(P(p,j)\) for player \(p\) winning \(j\) points. These are always signed from player zero's perspective. A drop also counts as winning the old stake. The chance of winning a match is \(F_k(n,m)\) in [points-to-go coordinates](point-prices.md). Then

\[
 F_k(n,m)=H_k\big((F_k(n-j,m),F_k(n,m-j))_{1\le j\le D}\big)
 \quad\text{for }n,m>D.
\]

All results below concern this operator with the actual standard opening and optimal play including the cube. They require no fitted game-outcome probabilities.

## A locally exact identity

Set \(z(p,j)=(-1)^p j\) and \(q_\sigma(p,j)=j^2-\sigma j\). For every \(k\) there is a **unique** number \(\sigma_k\) with

\[
   H_k(z+u q_{\sigma_k})=0
   \quad\text{throughout some interval }[-\delta,\delta],\quad\delta>0.
\]

It is **rational** and \(1\le\sigma_k\le D\). At the ordinary fair payout \(z\), both players can have tied choices. The coefficient allows optimal play to change at the tie. A ratio of moments under arbitrarily chosen optimal money policies need not be a certificate for it.

### Proof

1. The two-game comparison theorem gives monotonicity, preservation of nonnegative affine changes in prizes, and the uniform Lipschitz bound with constant one. Only \(2D\) coordinates need checking. Player exchange negates the value if one exchanges players and negates their prizes. Hence \(H_k(z)=0\).
2. Values are affine on segments between points sharing one of finitely many labels. Record the decisions witnessing the min and max operations in every checker, opening and cube calculation using the solved vector. The convex combination of two vectors with matching labels satisfies every Bellman equality, even around cycles. Fixed point uniqueness identifies the new vector. This also covers equality of competing choices.
3. From **any** fixed prize schedule \(p\), all sufficiently short segments are affine starting at \(p\), simultaneously in every direction. Discard labels whose closures omit \(p\). A neighbourhood misses all these labels because there are only finitely many. For a remaining endpoint \(q\), its label's closure contains \(p\). Pass to the closure in the segment equality for that fixed \(q\) using continuity.
4. At \(u>0\) the test value is continuous and decreases by at least \(u\Delta\) when \(\sigma\) increases by \(\Delta>0\), since every award has \(j\ge1\). The signs at \(1,D\) bracket zero. Choose \(u\) small enough that **all** these endpoints are in the previous neighbourhood of \(z\). This is possible by continuity in the two coefficients of \(j^2,j\) at zero. The unique root now works on the segment from \(0\) to \(u\), and on its reflection by player exchange.
5. Choose a rational positive scale in that segment. The value at any rational candidate slope is rational by the [finite full-board solver](../DoubleSix/Exact.lean). Apply step 3 again, this time from the root, to find a short interval to its right with exactly affine value. Take any two distinct rational slopes \(b,c\) in it. If their values are \(B,C\), strict decrease gives \(B\ne C\), and the root is \((bC-cB)/(C-B)\).

This last argument proves rationality without giving a search tolerance for numerical interpolation. Two nearly collinear observations, or two equal answers at successive scales, do not certify that the segment is valid all the way to zero.

### Verification map

| Statement | Lean source |
|---|---|
| Scores, affine comparison, reflection | [HeatPrice](../DoubleSix/HeatPrice.lean) |
| Finite labels for all convex weights | [Cell](../DoubleSix/Cell.lean), [CellGame](../DoubleSix/CellGame.lean) |
| Local segments and continuity | [HeatStar](../DoubleSix/HeatStar.lean) |
| Strict decrease and unique root at each positive scale | [HeatRoot](../DoubleSix/HeatRoot.lean) |
| One common root near zero, both signs | [HeatScale](../DoubleSix/HeatScale.lean) |
| Exact rational oracle and rationality of the root | [HeatRational](../DoubleSix/HeatRational.lean) |

The cap is fixed here. Removing the cap as the match length grows would require bounds uniform in \(k\) or another argument. No numerical value for the full starting position is asserted.
