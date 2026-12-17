import Exact
import TraceArena
import RuleSpec

namespace ClassicGames.Checkers

open Retrograde History

theorem measure_link (p : Position) (pb : Position × Bool) (hm : pb ∈ historyMoves p) :
    if pb.2 then measure pb.1 < measure p else measure pb.1 ≤ measure p := by
  cases h : pb.2 with
  | false => simpa [h] using Nat.le_of_eq (boardQuiet p pb hm h)
  | true => simpa [h] using boardProgress p pb hm h

abbrev FullNode := Trace.FullNode historyMoves

def fullValue (s : FullNode) : Value := exactValue (Trace.project historyMoves s)

def fullMove (s : FullNode) : Option FullNode :=
  match exactMove (Trace.project historyMoves s) with
  | none => none
  | some t => (Trace.rawMoves historyMoves s).find?
      (fun m => decide (Trace.project historyMoves m = t))

theorem full_value_correct (s : FullNode) :
    (fullValue s = .win ↔ Forces (Trace.traceArena historyMoves) .win s) ∧
    (fullValue s = .loss ↔ Forces (Trace.traceArena historyMoves) .loss s) ∧
    (fullValue s = .draw ↔ ¬ Forces (Trace.traceArena historyMoves) .win s ∧
                           ¬ Forces (Trace.traceArena historyMoves) .loss s) := by
  have h := value_correct (Trace.project historyMoves s)
  have hw := Trace.trace_forces_iff historyMoves measure measure_link .win s
  have hl := Trace.trace_forces_iff historyMoves measure measure_link .loss s
  unfold fullValue
  rw [hw,hl]
  exact h

theorem full_move_correct (s : FullNode) (h : Trace.rawTerminal historyMoves s = none) :
    ∃ t, fullMove s = some t ∧ t ∈ Trace.rawMoves historyMoves s ∧
      fullValue t = (fullValue s).other := by
  obtain ⟨t, hbest, hmem, hvalue⟩ := move_correct (Trace.project historyMoves s) h
  have hmap := Trace.project_moves historyMoves measure measure_link s
  rw [← hmap] at hmem
  obtain ⟨u, hu, he⟩ := List.mem_map.mp hmem
  unfold fullMove
  rw [hbest]
  cases hf : (Trace.rawMoves historyMoves s).find?
          (fun m => decide (Trace.project historyMoves m = t)) with
  | none =>
    have hneg := List.find?_eq_none.mp hf u hu
    simp [he] at hneg
  | some z =>
    have hm := List.mem_of_find?_eq_some hf
    have hb : decide (Trace.project historyMoves z = t) = true := List.find?_some (p := fun m : FullNode => decide (Trace.project historyMoves m = t)) hf
    have hp := of_decide_eq_true hb
    exact ⟨z,by exact hf,hm,by simpa [fullValue,hp] using hvalue⟩

#print axioms full_value_correct
#print axioms full_move_correct
end ClassicGames.Checkers
