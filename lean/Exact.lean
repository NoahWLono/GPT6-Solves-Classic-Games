import Progress
import RankedEval

namespace ClassicGames.Checkers

open Retrograde History

def measure (p : Position) : Nat := potential p.board

theorem boardProgress (s : Position) (pb : Position × Bool)
    (hmem : pb ∈ historyMoves s) (h : pb.2 = true) :
    measure pb.1 < measure s := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hmem
  exact (moves_facts hm).1 h

theorem boardQuiet (s : Position) (pb : Position × Bool)
    (hmem : pb ∈ historyMoves s) (h : pb.2 = false) :
    measure pb.1 = measure s := by
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hmem
  exact (moves_facts hm).2 h

def rank : Node Position → Nat := nodeRank historyMoves measure

theorem descends (s t : Node Position) (h : t ∈ prunedMoves historyMoves s) :
    rank t < rank s :=
  pruned_rank historyMoves measure boardProgress
    (fun s pb hm hq => Nat.le_of_eq (boardQuiet s pb hm hq)) h

/-- Exhaustive executable evaluator for the current formal model.
    It is not a practical opening solver: no transposition cache or tablebase
    compression is used; neither the opening nor all positions were evaluated. -/
def exactValue : Node Position → Value :=
  rankEval (prunedArena historyMoves) rank descends

def exactMove : Node Position → Option (Node Position) :=
  bestMove (prunedArena historyMoves) rank descends

theorem value_correct (s : Node Position) :
    (exactValue s = .win ↔ Forces (fullArena historyMoves) .win s) ∧
    (exactValue s = .loss ↔ Forces (fullArena historyMoves) .loss s) ∧
    (exactValue s = .draw ↔ ¬ Forces (fullArena historyMoves) .win s ∧
                            ¬ Forces (fullArena historyMoves) .loss s) := by
  have h := classification (rankEval_valid (prunedArena historyMoves) rank descends) s
  simpa only [← cap_pruning historyMoves, exactValue] using h

theorem move_correct (s : Node Position) (h : boardTerminal historyMoves s = none) :
    ∃ t, exactMove s = some t ∧ t ∈ fullMoves historyMoves s ∧
      exactValue t = (exactValue s).other := by
  obtain ⟨t,ht,hm,hv⟩ := bestMove_correct (prunedArena historyMoves) rank descends s h
  exact ⟨t,ht,(List.mem_filter.mp hm).1,hv⟩

/-- Executable sample fixtures, not a coverage claim. -/
def captureFixture : Node Position := some (initial (twoKings 0 5))
def cappedFixture : Node Position := some ⟨twoKings 0 31, [], 80⟩

#print axioms value_correct
#print axioms move_correct
end ClassicGames.Checkers
