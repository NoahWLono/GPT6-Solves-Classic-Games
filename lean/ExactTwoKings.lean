import FrozenCheck
import FreshTransfer

namespace ClassicGames.TwoKings

open Retrograde

/-- This auxiliary arena keeps the nonplayable padding indices closed by
self-loops. Its real positions have the same moves as the two-king fixture.
A capture finishes the opponent's game and resets the draw history clock. -/
def boardMoves (s : State) : List (State × Bool) :=
  if s ≠ captured ∧ (squares s).1 = (squares s).2 then [(s, false)]
  else (legalMoves s).map fun t => (t, decide (t = captured))

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem boardFrozenCheck : check (History.boardArena boardMoves) frozen states = true := by
  decide +kernel

theorem boardFrozenValid : Valid (History.boardArena boardMoves) frozen :=
  valid_of_check covered boardFrozenCheck

theorem rankBoundCheck : states.all (fun s => decide (frozen.rank s < History.quietLimit)) = true := by
  decide +kernel

theorem rankBound (s : State) : frozen.rank s < History.quietLimit :=
  of_decide_eq_true (List.all_eq_true.mp rankBoundCheck s (covered s))

/-- The kernel-proven table is exact for every two-king board in fresh
history, including the literal prospective repetition and 40-move draw
claims. No monotonicity assumption about an opponent's play is used. -/
theorem exactFresh (s : State) :
    (frozen.label s = .win ↔ Forces (History.fullArena boardMoves) .win (some (History.initial s))) ∧
    (frozen.label s = .loss ↔ Forces (History.fullArena boardMoves) .loss (some (History.initial s))) ∧
    (frozen.label s = .draw ↔
      ¬ Forces (History.fullArena boardMoves) .win (some (History.initial s)) ∧
      ¬ Forces (History.fullArena boardMoves) .loss (some (History.initial s))) :=
  History.fresh_classification boardMoves frozen boardFrozenValid s (fun _ => rankBound s)

theorem drawAnyHistory (s : History.State State) (h : frozen.label s.current = .draw) :
    ¬ Forces (History.fullArena boardMoves) .win (some s) ∧
    ¬ Forces (History.fullArena boardMoves) .loss (some s) := by
  obtain ⟨hw, hl⟩ := (classification boardFrozenValid s.current).2.2.mp h
  exact History.history_draw_of_board_draw boardMoves s hw hl

#print axioms exactFresh
#print axioms drawAnyHistory

end ClassicGames.TwoKings

