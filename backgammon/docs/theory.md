# Values, stopping and the unbounded stake

## The objective

A strategy specifies a distribution over legal actions at every decision history, including off-path histories. Both players observe the entire state and history. For a fixed initial state s and strategies σ,τ define J_s by expectation of player 0's signed reward. Infinite play is assigned 0. The **strong** task is to certify at every legal state both a value v and policies realizing
\[
 J_s(σ',τ)\le v_s=J_s(σ,τ)\le J_s(σ,τ')
\]
for arbitrary unilateral alternatives. This includes each post-roll trace decision, pre-roll cube offer, response, owner, score and Crawford status. An ε saddle here means each security guarantee is within ε of the value. An interval for the value alone need not certify either policy. A policy may be implicit via a certified argmax rule. Engine ratings, sample estimates and trained predictions are different objects.

For states in fixed player coordinates put opt₀=max, opt₁=min. Write W(t,h) for the continuation after t scores h, including reset if needed. The following equations use the actual state updates in [rules](rules.md).

* M(t,d) = opt_t over all complete legal traces of the terminal award W or next Pre with roller 1−t.
* R(t) = sum of the 36 M(t,d) divided by 36. Opening is the 30-term average with t determined separately per pair.
* D(t) = opt_(1−t){W(t,c), R(t;2c,owner=1−t)}.
* P(t) = opt_t{R(t),D(t)}, omitting D when forbidden.

Cubeless ordinary equity retains gammons and backgammons. Win-only value uses single wins, as in a one-point match. Money equity counts signed points, possibly normalized by the current stake. Match utility uses the probability transform in the rules. A score-dependent match equity table gives continuation values at fresh openings only.

## A quantitative stopping argument

This develops [Koca, McMullen and Yep's 1994 discussion](https://www.bkgm.com/rgb/rgb.cgi?view+1423). We give an additive potential and explicit constants. No claim of priority. Count ordinary checker turns, including forced dances. A pass can only shorten the game.

**1. Clear a possible obstruction.** If both are on the bar, at least one player A can enter on some d. Prescribe d-d on each of A's next five turns and 1-1 on each intervening opponent turn, stopping this prescription as soon as simultaneous bars cease. While both remain barred at turn boundaries every move is an entry, the d lane remains available to A, and each opponent turn adds at most one to A's bar (one repeated landing site). If A remains barred, each A turn removes four. At most five opponent turns precede or interleave five A turns. But 15+5−20≤0. Thus this stage requires at most ten prescribed ordered rolls. If both start barred and the other player acts first, their entries are in A's home and cannot shut A's lane.

**2. Progress with even dice.** Starting without simultaneous bars, maintain the invariant that if both are barred, at least one has an open even entry. Indeed any nonempty turn ending with both barred consists solely of entries and leaves the mover with an open entry at the last die. A dance changes nothing. This also explains why two closed homes with both barred are unreachable under any rolls.

Give a checker at own distance p weight
\[
 f(0)=0,\quad f(2i+1)=i+1,\quad f(2i)=12+i(i+1)/2\quad (i>0).
\]
The bar has weight 13. Each legal even step decreases the total weight by at least 1. Without a hit this follows along each parity chain or at bear-off. For an odd source hitting an even victim, the victim's old weight is at least 13. For even source 2i landing on 2j, the hit increases the opponent's weight by j and the mover saves at least j+1. The initial total never exceeds 30·90=2700.

At least one player can use some even die. If both are barred this is the invariant. Otherwise inspect a barred player first, or either player if neither is barred. If the farthest p≤4, a 4 can bear it off. If p≥5 and neither 2 nor 4 can move it, both targets are made by the opponent. That opponent is unbarred and can move 2 between those points. These claims concern possible first steps. The maximum-use rule cannot turn a nonempty possibility into a dance.

For each pair of consecutive turns require both rolls to be even and at least one move overall, or earlier termination. If the first player has a playable even number, five ordered even pairs contain it. Otherwise they dance on all nine even pairs and the second has a playable even number. Hence success has conditional probability at least 45/1296=5/144. These requirements depend only on the current board. Allowing a pass at any stage preserves the lower bound.

**3. Uniformity.** In B=10+2·2700=5410 ordinary turns the probability of completion is at least
\[
 δ=36^{-10}(5/144)^{2700}.
\]
An adaptive prescription that exits a stage early uses fewer factors ≤1. In particular all strategies, even cooperating to delay, have tail at kB bounded by (1−δ)^k by conditional induction. Mean ordinary turns ≤B/δ. A pending fixed Move may first require one extra turn. Opening ties have geometric tail (1/6)^n and are eliminated in the equations. These are deliberately conservative sufficient bounds. This proof uses the mutual-lock exclusion, not full reachability.

## Consequences and certificates

Compress each pre-roll through its cube and roll decisions to the next pre-roll or award. For fixed terminal or already solved lower-away boundary values, call this finite operator T. It is monotone, nonexpansive in sup norm and T^B is (1−δ)-Lipschitz. Indeed evaluate two boundary vectors on the same policy pair through B steps. They differ only on survival. Taking max and min preserves a uniform difference bound. This gives a unique fixed point by contraction on finite real vectors (T commutes with T^B). At that vector choose attaining actions in every nested decision. One-sided deviations give opposite conditional Bellman inequalities. Iterate to any finite horizon and bound the remaining term by a uniform bound times survival. Taking the limit proves the saddle inequalities against even history-dependent randomized deviations. The match induction starts at away sum two and uses strictly smaller sums after awards. All stakes in these models are bounded.

An exact algorithm in principle enumerates pure positional decision tables, solves (I−Q)v=r over rationals for each pair and tests all Bellman inequalities and selected equalities. Q is substochastic with row sums of Q^B ≤1−δ, so inversion is legitimate. The argument above ensures success, but does not make enumeration feasible. For interval certificates verify L≤TL, TU≤U and L≤U including terminal data. Monotonicity and convergence enclose v. Restrict maximizer to a candidate when checking L and minimizer when checking U to get policy guarantees U−L. An alternative uniform residual η for a single T step implies error ≤Bη/δ by telescoping and contraction. The bound is practically useless on the full board. Smaller subgames merit local ranks or computed barriers. Neural ordering is safe if the verifier still checks every deviation.

## An undefined expectation from the ordinary opening

See [Tanenbaum, Wong et al., 1997](https://www.bkgm.com/rgb/rgb.cgi?view+366) for the classic high-dance pathology and the attribution to Floyd. Here is a different asymmetric witness with a legal prefix and a specified exit, avoiding assumptions about optimal recubes or the result after a hit.

Follow the [15-turn prefix](../src/money.py) without offers whenever the prescribed ordered rolls occur, otherwise never use the cube. This reaches the indicated pre-roll with probability at least (1/30)·36^(−14)>0. Both players are on the bar. Player 1, first to act, faces five closed points, player 0 faces four. The dance probabilities are x=25/36 and y=16/36. Offer and take on every turn while dancing. The taker always owns the next offer. After the first non-dance, make any legal play. Neither side can finish on that turn. The next player offers and the previous roller passes. This profile is legal even with Jacoby.

After k complete dance pairs the probability of first escaping on player 1's roll is (xy)^k(1−x) and the signed payoff for player 0 is +2·4^k. For player 0's escape the probability is (xy)^k x(1−y) and payoff −4·4^k. Both absolute contributions grow geometrically with ratio 4xy=100/81>1. The game stops almost surely yet **both** positive and negative parts have infinite expectation. Thus unrestricted ordinary expected payoff on all legal profiles is undefined. A formal recurrence alone cannot fix this. This does not exclude a solution under specified admissibility, wealth limits, a stake cap or a distinct limiting convention. In particular no inference about optimal actions in this example follows from the construction.
