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

This develops the residue-class approach in [Koca, McMullen and Yep's 1994 discussion](https://www.bkgm.com/rgb/rgb.cgi?view+1423). We give an additive potential and explicit constants. Count ordinary checker turns, including forced dances. A pass can only shorten the game.

**1. Escape.** Call a board good if either simultaneous bars are absent or at least one player can enter with 3 or 6. A good state stays good when all moves use threes and sixes. Indeed a turn ending with the mover barred must have consisted entirely of entries, if it had any moves at all. The last entry leaves its lane available. A dance does not alter the board. The same observation for unrestricted dice excludes the mutual lock at every reachable state.

If the board is bad, it is simultaneously barred. In the absence of mutual lock at least one player A can enter on some die d. Until goodness holds, prescribe d-d for A and 3-3 for the other player. The other player must dance while the board is bad. As long as A remains on the bar each A turn removes four, since entry can be repeated. Fifteen checkers require at most four such turns. This takes at most eight prescribed ordered rolls, even if the opponent is on roll. We allow nine to match the conservative Lean construction.

**2. Descent modulo three.** Give each checker at own distance p a nonnegative integer weight

\[
 f(0)=0,\qquad f(3i+1)=i+1,\qquad f(3i+2)=9+i,\qquad
 f(3i)=8+i(i+1)/2\quad (i>0).
\]

The bar has weight 9. A step using 3 or 6 lowers the total weight by at least one. Without a hit this follows from descent along each residue class or bearing off. A step from residue 1 or 2 hits a checker of residue 0 or 2 respectively, of weight at least 9. For a hit from 3i onto 3j, the victim has weight 9−j. Its relocation costs j and the mover saves at least j+1. No weight exceeds 44, so the initial sum is at most 1,320. Compare the original even-dice construction, which used a maximum of 90 per checker.

At least one player has a possible first step using 3 or 6. Simultaneous bars are handled by goodness. Otherwise inspect a barred player or either unbarred player if neither is barred. If the farthest p≤6, use a 6. If p≥7 and neither a 3 nor a 6 works, the opponent has made both targets. That opponent is unbarred and can move 3 from one of the two points to the other. The maximum-use rule cannot turn a nonempty possibility into a dance.

For each pair of consecutive turns require both rolls to be drawn from {3,6}², with at least one move overall or earlier termination. If the first player has a playable number in {3,6}, three ordered pairs contain it. Otherwise the first player dances on all four pairs and the second has such a number. Hence the conditional probability is at least 12/1296=1/108. These requirements depend only on the current board.

**3. Uniformity.** In B=9+2·1,320=2,649 ordinary turns, the probability of completion is at least

\[
 δ=36^{-9}108^{-1320}.
\]

An adaptive prescription that exits early uses fewer factors ≤1. All strategies, even cooperating to delay, have tail at kB bounded by (1−δ)^k by conditional induction. The mean number of ordinary turns is at most B/δ. A pending fixed Move may first require one extra turn. Opening ties have geometric tail (1/6)^n and are eliminated in the equations. The earlier formal proof obtained B=2,651 with only doubles. The stronger kernel-checked result below supersedes both bounds. These bounds are deliberately conservative. They use the mutual-lock exclusion and require no test of opening reachability.

## Faster forced completion

**Theorem.** For 1 ≤ n ≤ 15 checkers per side, every unlocked live state has a contingent prescription of doublets forcing completion in at most 92n ordinary turns. Thus for the full game use B = 1,380 and δ = 36^−1380 in the survival and contraction estimates. The prescribed dice depend on the observed board. No single predetermined sequence is claimed to work for all choices.

Add one to the preceding weight for each active checker, one more for each checker on 24, and a point per side having at least one checker on the bar. The resulting height is at most 46 per checker including the bar indicators. For steps of 3 and 6, [finite inequalities](../DoubleSix/Stride.lean) imply the following.

* A six drops the height by at least two, even after a hit creates a new bar.
* A three drops the height excluding both bar indicators by at least one. Including the indicators still gives one when the opponent is already barred. It also gives one if the mover is unbarred and the opponent has no blot on 7 through 24. In the latter case all possible hits are on 1 through 6. Either condition is preserved through further threes.
* If a double three clears a bar and either the opponent is barred or the first entry cannot hit, the turn drops the height by at least two. With one step the bar bonus suffices. With two or more steps it pays for any new opposing bar. If the bar remains occupied after a legal first entry, four entries are mandatory, also sufficient.

From a good board, play a six doublet if either player can. When this requires waiting for the second player, choose a six doublet first to force a dance. Suppose neither player can play a six.

1. With both barred, goodness gives a legal three for at least one. Use the entry case.
2. If only A is barred, B has a made point on 6. If B has a checker on 3, the two checkers on 6 can both advance there on threes. Otherwise A can enter without hitting.
3. When neither player is barred, each checker at p > 6 faces a made point on 31−p in the other frame, since six is blocked. The same argument in reverse shows p is made. Each side has at least one such point or could play six. For a pair of opposing made points p and 31−p, the three targets coincide in absolute coordinates. If one side is blocked the other can move both checkers onto its own point. Regardless of the maximizing dice order, a legal double three therefore uses at least two steps. The no-blot condition applies.

Thus within at most two turns a doublet can be prescribed giving two units of progress. [Tempo](../DoubleSix/Tempo.lean) and [Rapid](../DoubleSix/Rapid.lean) formalize the cases and induction. Even a bad board fits this bound. On becoming good in the escape procedure the waiting side still has a barred checker. This reduces the maximum height by 35, paying for the at most nine escape turns and any rounding. [Tail](../DoubleSix/Tail.lean) applies conditional induction and [Depth](../DoubleSix/Depth.lean) propagates the bound to the precision budget. The new exponent remains much too large for general numerical approximation by this bound alone.

## Consequences and certificates

Compress each pre-roll through its cube and roll decisions to the next pre-roll or award. For fixed terminal or already solved lower-away boundary values, call this finite operator T. It is monotone, nonexpansive in sup norm and T^B is (1−δ)-Lipschitz. Indeed evaluate two boundary vectors on the same policy pair through B steps. They differ only on survival. Taking max and min preserves a uniform difference bound. This gives a unique fixed point by contraction on finite real vectors (T commutes with T^B). At that vector choose attaining actions in every nested decision. One-sided deviations give opposite conditional Bellman inequalities. Iterate to any finite horizon and bound the remaining term by a uniform bound times survival. Taking the limit proves the saddle inequalities against even history-dependent randomized deviations. The match induction starts at away sum two and uses strictly smaller sums after awards. All stakes in these models are bounded.

An exact algorithm in principle enumerates pure positional decision tables, solves (I−Q)v=r over rationals for each pair and tests all Bellman inequalities and selected equalities. Q is substochastic with row sums of Q^B ≤1−δ, so inversion is legitimate. The argument above ensures success, but does not make enumeration feasible. For interval certificates verify L≤TL, TU≤U and L≤U including terminal data. Monotonicity and convergence enclose v. Restrict maximizer to a candidate when checking L and minimizer when checking U to get policy guarantees U−L. An alternative uniform residual η for a single T step implies error ≤Bη/δ by telescoping and contraction. The bound is practically useless on the full board. Smaller subgames merit local ranks or computed barriers. Neural ordering is safe if the verifier still checks every deviation.

## An undefined expectation from the ordinary opening

See [Tanenbaum, Wong et al., 1997](https://www.bkgm.com/rgb/rgb.cgi?view+366) for the classic high-dance pathology and the attribution to Floyd. Here is a different asymmetric witness with a legal prefix and a specified exit, avoiding assumptions about optimal recubes or the result after a hit.

Follow the [15-turn prefix](../src/money.py) without offers whenever the prescribed ordered rolls occur, otherwise never use the cube. This reaches the indicated pre-roll with probability at least (1/30)·36^(−14)>0. Both players are on the bar. Player 1, first to act, faces five closed points, player 0 faces four. The dance probabilities are x=25/36 and y=16/36. Offer and take on every turn while dancing. The taker always owns the next offer. After the first non-dance, make any legal play. Neither side can finish on that turn. The next player offers and the previous roller passes. This profile is legal even with Jacoby.

After k complete dance pairs the probability of first escaping on player 1's roll is (xy)^k(1−x) and the signed payoff for player 0 is +2·4^k. For player 0's escape the probability is (xy)^k x(1−y) and payoff −4·4^k. Both absolute contributions grow geometrically with ratio 4xy=100/81>1. The game stops almost surely yet **both** positive and negative parts have infinite expectation. Thus unrestricted ordinary expected payoff on all legal profiles is undefined. A formal recurrence alone cannot fix this. This does not exclude a solution under specified admissibility, wealth limits, a stake cap or a distinct limiting convention. In particular no inference about optimal actions in this example follows from the construction.
