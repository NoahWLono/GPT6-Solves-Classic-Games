# What ordinary stake caps can tell us about the unlimited game

Consider one money game. Use signed points for player 0 per unit of current stake. Compare the [normalized equations](unlimited.md) with the actual finite game imposing a common cap \(2^k\). All results below apply to the full 15-checker rules, with and without Jacoby. They do not presume uniqueness of the unlimited equations.

## Two interleaved limits

Suppose the current cube is owned by player \(i\) and has exponent \(e\ge1\). Put \(n=k-e\). After n further takes the owner will be

\[
  q=\begin{cases}i& n\text{ even},\\1-i& n\text{ odd}.\end{cases}
\]

On this subtree the common cap is equivalent to limiting **only q** at that exponent. The other player never owns at the cap and therefore cannot offer there. Before it both games agree. This identity includes the next mandatory roll after a take. It is false as a general argument from center, where the identity of the first offerer is unknown.

[CapMirror](../DoubleSix/CapMirror.lean) proves equality for related finite games, allowing different units and different cube labels. The relation keeps track of the common number of possible future takes, who would own at the last take, and the ratio of the current and original stakes. [CapOwned](../DoubleSix/CapOwned.lean) applies this to the actual finite money rules and the personal game that starts at exponent 1 with personal limit \(n+1\). Consequently the common-cap value in current-stake units equals \(v_q(n)\), using the notation of [personal limits](unlimited.md#a-squeeze-by-ordinary-finite-stochastic-games).

[CapNest](../DoubleSix/CapNest.lean) proves that \(v_0(n)\) is nondecreasing in n and \(v_1(n)\) nonincreasing. Relaxing a personal restriction can only help that player. Together with the [previous limits](../DoubleSix/Personal.lean), this proves a complete characterization for each owned coordinate.

* The caps ending in player 0 ownership converge from below to the **least** normalized fixed point a.
* The caps ending in player 1 ownership converge from above to the **greatest** fixed point b.
* The full cap sequence converges at that coordinate if and only if \(a=b\) there. The limiting gap between the parity subsequences is exactly the interval of uncertainty between the two extrema in width.

[CapSequence.limits](../DoubleSix/CapSequence.lean) checks these claims for the exponent-1 seed. The scaling identity handles arbitrary positive starting exponents.

## Direction of a reply change

Take player 0 as the roller and player 1 as the offeree. After a take, player 1 owns. The roller's normalized price A at that point can be compared to \(1/2\) to decide whether to take or pass. With an even number of remaining takes the capped A is at least the A in **every** normalized fixed point. With an odd number it is at most every such A. For an even remainder, the only possible strict reversal is capped pass and unlimited take. For an odd remainder it is capped take and unlimited pass.

This explains the [alternating direction](chapters.md#when-the-cap-changes-the-best-reply) observed over 7,953,353 last-three positions. The direction is a general theorem. The amounts and counts come from native replay.

## A necessary and sufficient test for uniqueness

At center both \(v_0(n)\) and \(v_1(n)\) still apply as bounds on the common-cap value, with cap \(2^{n+1}\). [CapMiddle.bracket](../DoubleSix/CapMiddle.lean) compares equal absolute cube states in the three arenas. The common cap gives fewer options to player 1 than the game limiting player 0 alone, and fewer to player 0 than the game limiting player 1 alone.

There is only one normalized fixed point if and only if **every first take price converges as the common cap increases**. Test all legal boards and either player on roll with the other owning the 2 cube. No other cube coordinates are required. [CapUnique.test](../DoubleSix/CapUnique.lean) is the Lean statement. With uniqueness the same argument gives uniform convergence of the entire vector of seeded values, since the state set is finite.

For the converse the two subsequence limits agree on those post-take coordinates. If \(x,y\) are fixed points and every take price in x is at most its counterpart in y, the same is true everywhere. Indeed, where \(x>y\), the max or min comparison with the ordered offer values implies that x is at most its roll value and y is at least its roll value. Stop the ordinary checker game on reaching a coordinate with \(x\le y\), paying x there. In this bounded stopping game x and y are lower and upper Bellman barriers. Comparison rules out \(x>y\) anywhere. Apply this to the greatest and least solutions.

This criterion does not decide whether the sequences actually converge throughout standard play. A common limit, even if established, would not give all unrestricted legal strategy pairs an ordinary expected payoff. See the [integrability obstruction](theory.md).

```sh
lake build DoubleSix.CapUnique
```
