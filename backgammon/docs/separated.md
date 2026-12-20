# Separated races

Use each side's own distances, with zero for off. A live position is separated when every cross-player pair sums to at most 24. These results concern **all** such 24-point positions, including races with checkers outside the home boards.

## Removing the other side from move generation

[Separated.lean](../DoubleSix/Separated.lean) proves that in a valid separated game, no legal move hits, the opponent never blocks, and an active side can play each die. Separation persists after the turn and player exchange. The single-die test reduces to choosing an active man strictly farther away than the die, or bearing a man off when home and either its distance equals the die or it is farthest and the die overshoots.

A subtlety arises with early finishes. With just a checker on point 1 and a 1–6 roll, a padded calculation might remove the checker with a 1 and do nothing with the 6. The higher-die rule excludes that trace. We need its endpoint to be legal. [Quota.lean](../DoubleSix/Quota.lean) uses the workload
\[
L_t(a) = \sum_{p\in a}\lceil p/t\rceil .
\]
A move of size t saves one unit exactly. A move of at least t saves at least one unit. For doubles, any prefix that clears the board forces all plays maximizing the number of dice to clear it. For distinct dice a short nonempty prefix has length one. A maximal legal trace must spend a die at least as large as that first die, either by using both or by the higher-die rule. The same workload argument applies. Lean checks the finite die-order case split in the kernel.

Thus padding a finished side for unused dice, and then deduplicating endpoints, preserves the set of legal end boards. [Padded.lean](../DoubleSix/Padded.lean), theorem `endpoints`, proves both directions. Recover an actual trace using the full priority rules. Distinguish this theorem on lists of checkers from a proof about the C++ packed representation.

## Finite stopping without a probability tail

Let
\[
C(a)=2\sum_{p\in a}p+\#\{p>0\}+\mathbf{1}_{\max p>1},
\quad D(a)=\lceil C(a)/6\rceil ,
\quad H(a,b)=\min(2D(a)-1,2D(b)).
\]

Every die played saves at least two clock units. If a checker still lies beyond the first point before a die of size at least two, that die saves at least four. With only checkers on the first point, every die used saves three. The last unit charged when the high checker disappears handles the transition between these cases. Consequently a full turn ending in a live position saves at least six units, even with 1–2. An early finish takes D to zero. [PipBound.lean](../DoubleSix/PipBound.lean) proves H strictly decreases under checker play followed by exchanging the players. In six-point homes, C ≤ 196, D ≤ 33 and H ≤ 65.

[RaceEval.lean](../DoubleSix/RaceEval.lean) proves that survival after H turns is identically zero, even with arbitrary mixtures of contingent plans. At any separated state, for any finite auxiliary cube type and rational award functions, H iterations of the exact operator from **any** constant give the full game's value. At home 65 suffice. For capped cubes the executable chart switches to that algorithm on separated states and retains the general search elsewhere. Pre-roll, reply and checker decisions agree with the saddle selectors. Every legal successor of a separated state stays in this subgame, so the general search is never needed there. This proves a finite evaluation algorithm, with potentially exponential repeated work before memoization.

In a money race with initial stake s, a turn permits at most one acceptance, hence absolute payments are at most 3s·2^H and a cap allowing H further doubles, including the current turn, cannot affect play. No nonintegrability issue arises on this slice. This last cap reduction is a mathematical argument separate from the Lean chart theorem.
