import FullExact
import LiveSupport

namespace ClassicGames.Checkers
open History Retrograde Wire

/-- A failed certificate or guard is a cache miss, never a guessed draw. -/
def guardedValue (rows : Support) (node : FullNode) : Value :=
  let s := Trace.project historyMoves node
  match s with
  | none => fullValue node
  | some state =>
    if liveSupportCheck historyMoves rows &&
        liveGuard (liveTable rows).rank (supportLead rows) state then
      match (liveTable rows).label state.current with
      | .draw => fullValue node
      | v => v
    else fullValue node

theorem guardedValue_exact (rows : Support) (node : FullNode) :
    guardedValue rows node = fullValue node := by
  unfold guardedValue
  cases h : Trace.project historyMoves node with
  | none => rfl
  | some st =>
    simp only
    split
    next ok =>
      simp only [Bool.and_eq_true] at ok
      cases v : (liveTable rows).label st.current with
      | draw => rfl
      | win =>
        have hf := support_live_force historyMoves rows ok.1 st .win ok.2 v
        have hf' := (Trace.trace_forces_iff historyMoves measure measure_link .win node).mpr (by simpa [h] using hf)
        exact ((full_value_correct node).1.mpr hf').symm
      | loss =>
        have hf := support_live_force historyMoves rows ok.1 st .loss ok.2 v
        have hf' := (Trace.trace_forces_iff historyMoves measure measure_link .loss node).mpr (by simpa [h] using hf)
        exact ((full_value_correct node).2.1.mpr hf').symm
    next => rfl

#print axioms guardedValue_exact
end ClassicGames.Checkers
