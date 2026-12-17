# Board-only values versus draw rights

A board-only label is not automatically a result under the World Checkers Draughts Federation rules. Rule 1.32.1 concerns demonstrating that a proposed next move would create the same position a third time; 1.32.2 looks at both players' own previous 40 moves, including captures and advances of uncrowned men. Neither is simply an automatic draw on a board coordinate. The engine does not implement the referee procedure or either draw claim.

A useful restricted argument, separate from the machine-checked results: if a ranked board-only win starts with **empty claim history**, the winner can choose the ranked witness and every reply on the opponent's turn decreases the rank. No board-and-turn state on the resulting line can repeat. A repeated board without a repeated turn is also excluded here: a repeated board cannot contain an intervening capture or promotion, and an odd number of ordinary moves flips the parity of the occupied row sum. A line strictly shorter than 80 plies cannot meet the two players' 40-move condition from empty history. Therefore these two optional claims cannot defeat a decisive strategy whose rank is below 80 under this fresh-history interpretation. This argument does not handle inherited history, and it is not yet formalized in Lean. The observed three-piece maximum decisive rank is 62 for the chosen board enumeration.

A tournament-rules strong solve still needs a precise definition of the query domain (reachable histories, or a clearly specified domain of consistent states), exact handling of draw claims there, and proof of correspondence between that model and the published rules. Do not silently assume that a board encountered late in a match has fresh history.

### Reusing exact labels across histories

For the same board and side, the lower-clock history may only have
a different phase-local repetition count for keys it has already visited
at least three times. The future count test is *exactly two*, and counts
already at three can never return to two before an irreversible move
resets both histories. Ordinary
moves match, including progress resets, while a draw claim in the
lower-clock history is also available in the higher-clock history if the
board is not already terminal. A forced outcome in the higher-clock
history therefore transfers down, and a draw label in the lower-clock
history transfers up. These are label guarantees, not distance or a
cached move from a different history.

Componentwise count ordering alone does not preserve claims: a legal
two-king circuit removes its prospective third-occurrence claim after an
additional lap. The checker rejects that pair even though all counts
weakly increase. A further lap with counts already saturated matches in
the allowed direction. A sound cache probe and corresponding Lean
fixtures are in `HistoryDominance.lean` and
`HistoryDominanceFixture.lean`. No performance gain is established and
the exact solver does not yet use the probe as a cache.
