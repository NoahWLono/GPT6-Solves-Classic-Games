# A deterministic divergent profile with one checker left

The issue with unlimited money is present even in a closed late endgame with **no possible blocking**. One can prove this using small integer inequalities. All surviving actions are real moves. The example does not assume equilibrium doubling.

## Reachability

Follow the [32 prescribed rolls and moves](../src/churn.py) from the standard opening. The opening is 6-5 with player 0 on roll. No cube is used on the way. If a roll differs, make no offers thereafter and play out legally. The specified prefix has probability (1/30)·36^−31 after removing opening ties. It reaches player 0 on the bar, player 1 on their own 6, each having borne off fourteen. The [Lean checker](../DoubleSix/LastPrefix.lean) verifies both participants remain active on the prefix, and validates each full-use turn or blocked dance. For the separate variant starting with one original checker on each 24, simply prescribe an opening 6-5 to reach (24,13). Both seeds work.

Use (p,q) for the distances of roller and opponent. A positive integer in the [25 by 25 table](../benchmarks/churn.txt) selects a position for the strategy. Rows correspond to p and columns to q, starting at 1. The table has 305 positive entries, a maximum of 5, and weights w(25,6)=4 and w(24,13)=4. All positive entries have p>4, q>0, p+q≠25. The Lean input packs each row as an integer with base-six digits, q=1 least significant. Off padding makes no difference to availability of a move.

## Policy

At every supported state the roller offers and the opponent takes. After each take the cube is owned by the next roller. Use the following rules.

* On **double ones**, play all four ones. Since p>4 this cannot finish the game. Set a flag. At the next pre-roll the new roller offers and the opponent passes, ending the game at the current stake.
* On any other ordered roll, play a legal trace maximizing the weight of the next board in the next roller's coordinates. Terminal positions have weight zero. Ties can prefer the given order, with the second order used if its weight is strictly larger. If even the largest weight is zero, play any legal trace and stop offering thereafter.

With one checker active per side any full order surviving with positive weight is unblocked, uses every die, and is therefore legal. A hit places the other checker on the bar. A non-surviving order can be assigned zero without losing a positive continuation. [LastLegal](../DoubleSix/LastLegal.lean) proves this refinement. [Relabel](../DoubleSix/Relabel.lean) transports the same trace between all permutations of the checker slots.

## Growth certificate

Write t(s,r) for the selected successor, with the reserved roll mapped to a zero-weight sentinel. The finite certificate is

    Σ over the 36 ordered rolls r of w(t(s,r)) ≥ 18 w(s).

The factor 18 is one half of the number of ordered rolls. This is the exact threshold for offsetting the stake doubling. To discover the table, start from 5 on legal contact pairs with p>4 and 0 elsewhere. Repeatedly replace each weight by its minimum with the integer floor of the best available weight sum divided by 18. This descending iteration over finitely many integers stops. The proof uses only the final inequalities. The [independent Python pass](../src/churn.py) uses all moves and both population sizes. The [Lean kernel replay](../DoubleSix/LastMatrix.lean) checks the compact single-checker transition function, with no external solver or native evaluation in the proof.

Let Cₙ(s) count the n-roll strings still on the support with no reserved exit. Then C₀(s) is 1 there and 0 elsewhere. Outside the support Cₙ(s)=0. Within it, Cₙ₊₁(s) is the sum of Cₙ at the selected successors. Induction gives

    5 Cₙ(s) ≥ 18ⁿ w(s).

Each of these strings followed by the reserved double ones contributes a disjoint event of probability 36^−(n+1), ending by pass at stake 2^(n+1). Conditional on the seed, the absolute expected contribution from these exits at index n is therefore

    2^(n+1) Cₙ(s) / 36^(n+1) ≥ w(s)/90.

The winner on these events alternates with n, regardless of what occurs on other paths. Both even and odd subsequences have divergent sums. Multiplying by the positive probability of the prefix preserves divergence. The unrestricted expected payoff has infinite positive and negative parts under this deterministic profile. The same proof works with or without Jacoby. The terminal event used in the proof is a pass.

This is compatible with the [exact one-original-checker security result](unlimited.md). The two profiles are different. Each *optimal* policy certified there forces a finite expected final stake against any opponent. The counterexample has both players following the specified escalating strategy.

The [Lean growth proof](../DoubleSix/LastFlow.lean) uses induction for all natural n. [LastSeries](../DoubleSix/LastSeries.lean) checks both subsequences of numerical contributions are unbounded, and transports the selected transitions to permuted boards. Identifying those contributions as probabilities of disjoint cylinder events and interpreting the unbounded partial sums as infinite positive and negative parts are paper arguments. A probability measure on infinite histories has not been formalized.
