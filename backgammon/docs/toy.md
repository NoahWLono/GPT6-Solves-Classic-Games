# A symmetric game attaining the comparison obstruction

**Scope.** This is an auxiliary stochastic game. It has no checker board. It isolates what can follow from symmetry, the cube, ordinary point multipliers, a stopping guarantee and optimal play. [The actual standard game](frontier.md) has a strictly smaller critical ratio.

Write \(R_0=(44-9\sqrt 6)/20\). The [two-copy argument](split.md) succeeds above \(R_0\). Here is a reason this threshold is hard to improve. For every real \(1\le r\le R_0\) there is a symmetric three-stage game using the ordinary cube with the following property. For all positive scores \(n,m\le N\), before or after spending Crawford, its fresh match-winning probability \(F_r\) satisfies
\[
             32N F_r(n,m) \ \ge\ rm-n+1/20 .
\]
The estimate holds even with a finite cutoff imposed against the first player. For any fixed integers \(0<v\le u<rv\), at scores \(ut,vt\) this gives
\[
     F_r(ut,vt)\ge (rv-u)/(32u)>0
\]
for all positive integers \(t\). Consequently no exponential decay estimate on every ray above a smaller threshold can follow from just those features. This conclusion also holds for the class with rational probabilities, by taking a rational \(r\) sufficiently close to \(R_0\) from below. It does not imply that all such games have the same critical ratio.

## Game

A and B have \(n,m\) points to go. Flip a fair coin for the first roller in stage S. To implement this with the usual opening contest, let the player winning the toss make a compulsory transition to S with the other player on roll. Each turn begins with the ordinary offer and response opportunities, then executes the stage if the game has not ended. The roller changes after each nonterminal turn. A take doubles the stake, transfers ownership to the taker and leaves the offering player to execute that same stage. Passing loses the old stake. No player can offer when the current stake suffices to win that player's match. The first game with a player one away disables offers under Crawford. A new game resets the stake to one and centers the cube.

* S advances to T.
* D advances to S.
* At T the roller chooses between two lotteries. **Simple** wins one stake with probability \(p\), otherwise loses one. **Risk** loses three stakes with probability \(w\), otherwise advances to D.

Define
\[
 \alpha=(13-10r)/3,\qquad \beta=(7-4r)/6,\qquad
 p=\frac{r-\beta}{1+r},\qquad w=\frac{\alpha+2\beta}{6+2\beta}.
\]
The probability of finishing on each visit to T is at least \(1/8\), for every policy. Even without a cutoff the match ends almost surely because points are awarded every game. All rewards and stakes in a fixed match are bounded.

## A strategy with a finite guarantee

A always takes. A offers only at S, whenever permitted there and B needs more than one point. At T choose risk exactly if A owns the cube and still needs more points than the stake. No restriction is imposed on B.

Use units in which winning the match pays \(32N\). Set \(H=rm-n\). At stake \(s\le2N\) assign credit \(H+sX\) with the following \(X\) in A's signs. The first letter of a column denotes the roller. The second denotes the owner or a centered cube C.

| Stage | AA | AB | AC | BB | BA | BC |
|---|---:|---:|---:|---:|---:|---:|
| S | \(\alpha\) | \(\alpha/2\) | \(\alpha\) | \(-\beta\) | \(-\beta/2\) | \(-\beta\) |
| T | \(-\beta/2\) | \(-\beta\) | \(-\beta\) | \(\alpha/2\) | \(\alpha/2\) | \(\alpha/2\) |
| D | \(-\beta/2\) | \(-\beta\) | \(-\beta\) | \(\alpha/2\) | \(\alpha\) | \(\alpha\) |

Include zero as another lower bound. When \(s\ge n\), use the additional lower bound \(4N\), sufficient for every entry. At the next lottery A's strategy ensures match victory with probability at least \(1/8\) in that stage alone if play gets there. If B needs only one and \(s<n\), \(H+s\alpha\le0\). This covers the missing S offer across Crawford and post-Crawford boundaries.

A fresh award of \(j\) points to A or B gives at least \(H+j\) or \(H-rj\), respectively, by induction on \(n+m\). The assertion holds also on reaching a boundary, since \(j\le6N\). To see the T comparisons, use
\[
 p-r(1-p)=-\beta,\qquad 1-p-rp=\alpha/2,
\]
\[
 3w-(1-w)\beta=\alpha/2,\quad
 -3rw+(1-w)\alpha+\beta/2
 =\frac{40r^2-176r+145}{12(6+2\beta)}\ge0.
\]
For example A with ownership risks a triple to reach D with B on roll and A still owning. That continuation has coefficient \(\alpha\). B's risk gives A a triple or reaches D with A on roll, where the worst coefficient is \(-\beta\). The deterministic stages switch the roller. A's S offer either wins a single or produces twice the BB entry of T. At any B offer, accepting gives at least the corresponding required credit. These comparisons preserve the bounds for every opposing action.

At a fresh opening the mean S coefficient is \((\alpha-\beta)/2\ge1/10\). A timeout at D loses at most \(4N\) of the required guarantee. Each additional T opportunity multiplies that loss by at most \(7/8\). Let \(b=1+\lfloor\log_2(80N)\rfloor\). Allow \(1+6b\) visits to T per game. As \((7/8)^6<1/2\), the loss from this timeout is at most \(1/20\). The fresh surplus covers it at **each** score in the induction. This proves the stated bound without passing a limit through a strategy optimization.

## Exact solver for the unrestricted duration of this game

Fix the remaining scores, stake, and ownership. Work down through stakes, so the value after any accepted offer is already known. Through D, S, T the roller flips three times. For each roller the only unknown returning branch is the risk continuation with coefficient \(t=1-w\). Every other action compares it with a known constant via min or max. For fixed ownership write \(x=f(y),\ y=g(x)\) for the two D values, with underlying affine functions \(a+ty,\ b+tx\). Then
\[
             x=f(g((a+tb)/(1-t^2))),\qquad
             y=g(f((b+ta)/(1-t^2))).
\]
To prove it, compose the two expressions. The composition is an affine map of slope \(t^2<1\) with constant min and max operations. If a nondecreasing contraction has fixed point \(z\), taking the maximum of its output and a constant \(c\) changes the fixed point to \(\max(c,z)\). The corresponding minimum statement holds as well. Thus one evaluation of the whole composition on the unconstrained affine fixed point suffices. This argument handles indifference exactly.

For \(r=1097/1000\), [the certificate](../certs/toy12.xz) contains 22,860 rational stage values through twelve points to go. For each score pair and both Crawford flags it stores the prices for all three stages, rollers, owners and powers of two through the first stake sufficient for both players. It includes redundant contexts. The [independent Bellman check](../benchmarks/check-toy12.txt) reads every rational, verifies reflection, the strategy bound, all 9,108 permitted offers and both T choices. The three integers after the score pair and spent flag denote stake, roller and owner, with 2 for center. Stage indices 0,1,2 denote S,T,D. The row values are hexadecimal rational numbers in A's match-probability units.

```sh
make test-toy
python3 src/check_toy.py certs/toy12.xz --state 3 2 0 1 0 2 0
lake build DoubleSix.ToyGateGame
```

**Proof boundary.** Lean proves the [lottery identities](../DoubleSix/ToyPrices.lean), [policy evaluation recurrence](../DoubleSix/ToyGame.lean), [finite lower guarantee](../DoubleSix/ToyMatch.lean), [score-ray and timeout bounds](../DoubleSix/ToySharp.lean), [clipping lemma](../DoubleSix/ToyClamp.lean) and [two-state formula](../DoubleSix/ToyGateGame.lean). The interpretation of the finite recurrence as a lower bound on the original game uses the specified legal policy, backward induction and nonnegativity of continuation probabilities at timeout. The [Python implementation](../src/toy.py) and [separate checker](../src/check_toy.py) use exact fractions. They have no verified compiler or Lean refinement proof.
