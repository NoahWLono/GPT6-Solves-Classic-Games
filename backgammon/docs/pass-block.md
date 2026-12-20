# Removing forced passes and saving one player's bar positions

**Scope.** The mathematical results on this page apply to the full 24-point, 15-checker unlimited money problem with either ordinary or Jacoby scoring. Work with live, unlocked positions. A forced pass here means playing zero dice. Declining a double ends the game and receives a separate price. All security statements refer to the [extremal guarantees against arbitrary unilateral deviations](attainment.md).

A single table of upper security values on turns where one designated player is both on roll and on the bar determines **both guarantees at every state**. Recovery uses an acyclic computation. We give the formula, prove convergence even at a discontinuous choice of local roots, and test a rounded implementation on two smaller populations.

## The six prices on one physical board

Give the players permanent names 0 and 1. For this paragraph quote each value in the roller's signs. A single global upper table in player 0's signs thus appears with **opposite** signs for the second roller. Denote the probabilities of an empty turn by \(p,q\). Freeze the values reached on nonempty turns. Let \(m,n,c\) be the three contributions to the expectation of rolling at opponent ownership, roller ownership and center, for player 0 on roll. Each includes the best checker value for every nonempty outcome weighted by its probability **before conditioning**, and zero for the empty outcomes. Write \(M,N,C\) for the corresponding contributions when player 1 rolls. See [StaticSplit](../DoubleSix/StaticSplit.lean).

Let \(X,Y\) be the two roller-owned values, \(A,B\) the opponent-owned values. An empty turn reverses the roller and changes the sign. A take transfers ownership, doubles the unit and forces a roll.
\[
  A=m-pY,\qquad B=M-qX,\qquad
  X=\max(n-pB,\min(1,2A)),\qquad
  Y=\max(N-qA,\min(1,2B)).
\]
The board is unlocked, so \(pq<1\). Eliminating the terms on an unraised roll gives \(X=f(Y)\) and \(Y=g(X)\), with
\[
  u=\frac{n-pM}{1-pq},\quad v=\frac{N-qm}{1-pq},\qquad
  f(y)=\max(u,\min(1,2(m-py))),\quad
  g(x)=\max(v,\min(1,2(M-qx))).
\]
Indeed \(x\le n-pM+pqx\) iff \(x\le u\), and likewise for the reverse comparison. The composed function is
\[
 f(g(x))=[h+t x]_{a}^{b},\quad
 a=f(\max(v,1)),\quad b=f(v),\quad h=2m-4pM,\quad t=4pq
\]
where brackets clamp to the indicated interval. The greatest solution in player 0's signs takes the largest X and the smallest Y. Compute
\[
 X=\begin{cases}
 [h/(1-t)]_{a}^{b} & t<1,\\
 b & t\ge1,\quad h+t b\ge b,\\
 a & \text{otherwise}.
 \end{cases}
 \qquad Y=g(X).
\]
For \(t\ge1\) the surplus \(h+(t-1)x\) increases weakly. If b fails the test then no point above a can be postfixed. This resolves a whole interval of tied roots when \(t=1,h=0\). Compute A and B by substitution. With \(o=\min(1,2A)\) and \(O=\min(1,2B)\), center for player 0 on roll is
\[
       \max\left(o,\min\left(\frac{c-pC}{1-pq}, c-p O\right)\right).
\]
Swap sides for the other center. For both scoring rules together the two owned pairs are shared. Only the two centered equations per convention require separate evaluation.

[Clipping](../DoubleSix/StaticClip.lean) · [choice of root](../DoubleSix/StaticRoot.lean) · [owned equations](../DoubleSix/StaticSolve.lean) · [center](../DoubleSix/StaticCenter.lean) · [board substitution](../DoubleSix/StaticBoard.lean) · [upper solution](../DoubleSix/StaticGreatest.lean)

## When can local roots be ambiguous?

A die is blocked when no legal first step uses that die. The empty-turn probability is the square of the blocked fraction, by mandatory dice use. Let the two sets of blocked faces be K and L. If player 1 has no checker on the bar, **every positive difference of two elements of K is playable by player 1**. Indeed let r be player 0's farthest active checker. For blocked dice \(d>e\), one must have \(d<r\), since otherwise the farthest checker could bear off. The two destinations from r are made by player 1. Their coordinates for player 1 are \(25-r+d\) and \(25-r+e\), so one can play between them. Taking differences from the largest blocked die suffices for
\[
  |K|+|L|\le7,\qquad |K||L|\le12,\qquad 4pq\le4/9
\]
whenever either bar is empty. The product bound is sharp. If both are barred, each number of blocked dice is exactly the number of made points in the opposing home. Except at mutual lock the product is at most 30.

[Difference and sharpness](../DoubleSix/StaticFaces.lean) · [probability and strict transience](../DoubleSix/StaticDice.lean) · [static counts](../benchmarks/static-count.txt)

| Static positions, 15 checkers each | Count | Also satisfy the [necessary home-entry condition](../DoubleSix/BarBoundary.lean) |
|---|---:|---:|
| Live and unlocked | 18,528,583,971,150,433,019 | |
| Player 0 barred | 8,591,076,548,947,655,358 | |
| Both barred | 3,946,990,417,075,739,349 | |
| \(t=1\) | 12,468,704,400 | 2,797,464,240 |
| \(t>1\) | 253,493,161,614 | 112,316,896,710 |

In the last two rows the condition requires at least one player to have an active checker on their own 19 through 24. It follows by considering the last nonempty turn. No reachability sufficiency is asserted. Local multiplicity requires \(t\ge 1\) **and** suitable prices on exits. Global multiplicity can also depend on cycles through different boards.

To count boards with r and s made home points and a checker on each bar, choose the points in \(\binom6r\binom6s\) ways. After reserving those checkers, take the coefficient of \(x^{14-2r}y^{14-2s}\) in
\[
 \frac{(1+x-xy)^{6-r}(1+y-xy)^{6-s}(1-xy)^{12}}
      {(1-x)^{20+r-s}(1-y)^{20+s-r}} .
\]
An unmade first home point may be a single, empty or occupied by the opponent, giving \(1+x+y/(1-y)\). The twelve middle points are unrestricted except for exclusive occupancy. Bar and off permit arbitrary extra checkers. To count failures of the necessary condition use \(1+x\) and \(1+y\) for the unmade points, leaving denominator powers \(14+r,14+s\). The [integer census](../scripts/static_count.py) checks both formulas against direct accumulation for every checker limit through 15, every pair r,s, with and without the test. These larger counts are computed externally.

## Why simultaneous elimination preserves the correct guarantee

Use permanent player 0 signs throughout. Let \(H(x,z)\) use x at live moving children and z on empty turns. The original operator is \(F(x)=H(x,x)\). Frozen at x, the six-entry equations involve disjoint blocks. The formulas above compute \(U(x)\), the greatest z satisfying \(z\le H(x,z)\). It is a fixed point and is monotone in x. This remains true at a jump of the selected root. To see maximality for inequalities one first bounds the owned pair by the scalar postfixed inequality, then substitutes into the other four bounds.

* If \(x\le F(x)\) then \(x\le U(x)\). If \(x\le U(x)\), then \(U(x)=H(x,U(x))\le F(U(x))\).
* Consequently U and F have the same greatest postfixed point b. This argument imposes no uniqueness hypothesis on the real normalized game.
* \(U(3)\le3\) by the stopped comparison on coordinates exceeding 3, applied to \(3\vee U(3)\). If \(U(x)\le x\) then \(U(x)\le F(x)\).
* Iterates from 3 decrease, and \(b\le U^n(3)\le F^n(3)\). The ordinary sequence converges to b, so the same holds for U without invoking continuity of U.

[Local inequalities](../DoubleSix/StaticMax.lean) · [assembly](../DoubleSix/StaticTable.lean) · [operator comparison](../DoubleSix/StaticStep.lean) · [limit](../DoubleSix/StaticLimit.lean)

## A sweep requiring only one player's bar rows

Use the rank \(25P_0+P_1\) with P the pip counts in permanent names. Every nonempty turn by 0 decreases this number. Each die used reduces \(P_0\) by at least one and any hit raises \(P_1\) by at most 24. A turn by 1 decreases rank unless it hits. With a hit, \(P_0\) increases by at least one and the entire roll spends at most 24 pips, so the rank increases strictly. The higher child always has **player 0 on roll and barred**. This also proves the same dependency direction for lexicographic \((P_0,P_1)\). Empty turns have already been eliminated.

Compute \(A(x)\) by applying U once in increasing rank order, with fresh values on smaller ranks and x elsewhere. For fixed x these equations are triangular. The unique result is monotone. For example, if \(U(x)\le x\), induction on rank gives \(A(x)\le U(x)\le x\). Substituting b gives \(A(b)=b\). Hence
\[
         b\le A^n(3)\le U^n(3)\le F^n(3).
\]
If \(x\le A(x)\), replacing the remaining old inputs with fresh ones can only increase the result, so \(A(x)\le U(A(x))\) and \(x\le b\). Here A denotes an entire sweep, separate from the earlier local scalar.

Write K for keeping the designated bar rows, R for loading only those rows and running a sweep, and \(T=KR\). We have \(RK=A\), so \(R T^n(K3)=A^{n+1}(3)\). The reduced equations have greatest postfixed point Kb, and \(z\le Tz\) certifies \(Rz\le b\). The opposite guarantee follows by exchanging permanent names and negating. Keeping only these rows between iterations is lossless. The implementation still needs working storage during a sweep.

[Rank proof](../DoubleSix/BarRank.lean) · [reads](../DoubleSix/BarDepend.lean) · [abstract sweep](../DoubleSix/RankSweep.lean) · [monotonicity and limit](../DoubleSix/BarSweep.lean) · [reconstruction and certificate theorem](../DoubleSix/BarSeeds.lean)

## Reproducing the finite tests

```sh
make test-blocks
PYTHONPATH=src python3 scripts/static_count.py
make test-pass
python3 src/safe_policy.py live 2 21,23 20,24 --bar --cube ours --dice 6 5
python3 src/safe_policy.py late 2 bar,21 3 --bar --cube theirs --dice 3 3
# Optional regeneration, including the three-way convergence comparison
make pack-pass
```

The [C++ block](../src/pass_block.hpp) evaluates the formula in signed 128-bit arithmetic. With D ordered outcomes, \(D\le36\), unit \(S\le2^{56}\), a moved sum is bounded by \(3S(D-k)\) for k empty outcomes. Final denominators need at most \(D^6\). Even \(12 S D^{12}<2^{124}\). Round toward player 0, iterate the directed local integer equations to equality and abort on a decrease, range violation or more than 4,096 corrections. The [Python fraction tests](../scripts/test_blocks.py) compare every rational and integer field including examples with multiple roots. Out of [4,480 cases](../benchmarks/static-blocks.txt), 46 displayed multiple roots and the worst correction took seven steps.

The [CPU experiment](../benchmarks/pass-sweeps.txt) starts at both trivial endpoints and stops at width at most \(128/2^{56}\) across all four rights. Wall times depend on concurrent jobs. Each search uses one thread.

| Variant | Live boards | Simultaneous steps | With local elimination | With elimination and rank order | CPU seconds, simultaneous / ordered |
|---|---:|---:|---:|---:|---:|
| One original | 601 | 65 | 65 | 18 | 0.009 / 0.005 |
| Last one | 601 | 72 | 72 | 18 | 0.009 / 0.005 |
| Two original | 106,552 | 242 | 242 | 60 | 25.561 / 5.104 |
| Last two | 106,552 | 249 | 249 | 61 | 27.790 / 5.189 |

Eliminating only the empty turns saved no iterations on these examples. At two checkers there are just 1,429 pairs with at least one nonzero pass probability. The ordering made the substantial difference. The [solver](../src/block_sweep.cpp) verifies the dependency direction on every generated edge. After five ordered sweeps each fresh restart produced identical final prices and identical checkpoint bytes.

### Small independent replay

Each [DSPS1 archive](../certs/pass) expands to eight little-endian 64-bit words followed by one row per retained board. The header records magic 0x3153505344, checker limit, last-of-fifteen flag, scale, iteration, live count, retained count and four fields. Scan increasing side IDs with the roller outermost, skipping illegal or finished pairs and those without a barred roller. Save four signed 64-bit upper prices per row in order of opponent, roller, ordinary center, Jacoby center. At two checkers that takes 271,296 bytes before compression. The expanded interval table with padding uses 7,884,864 bytes.

The [replay](../scripts/pass_archive.py) takes **one more sweep** from each archived checkpoint. It regenerates candidate point refinements and checks the whole new interval box with [independent move and decision verification](../src/check_fine.cpp). It separately regenerates the coarse finite-horizon game, checks the width and verifies the [weight inequalities for unique values and safe play](safe-money.md). This uses no other value archives. A malformed checkpoint does not get authority to assert any value or selector. See the [log](../benchmarks/pass-replay.txt) and [hashes](../certs/pass/manifest.sha256).

| Variant | Saved rows | Compressed bytes | Replayed width in units of \(2^{-56}\) | Point corrections | Further affine equalities |
|---|---:|---:|---:|---:|---:|
| One original | 25 | 860 | 16 | 0 | 0 |
| Last one | 25 | 696 | 20 | 0 | 0 |
| Two original | 8,476 | 235,600 | 68 | 10,044 | 0 |
| Last two | 8,476 | 188,332 | 70 | 8,430 | 3 |

Use the [safe policy API](safe-money.md#reproduce-and-use) with `bar=True` or the CLI with `--bar`. The same fallback and monitoring instructions apply. The Lean theorems concern the mathematical operator and exact ranking. The compiled search, archive decoder and independent integer verifiers are external implementations. The reduction alone leaves over eight quintillion bar rows on the full static domain. It does not resolve possible gaps in the standard game.
