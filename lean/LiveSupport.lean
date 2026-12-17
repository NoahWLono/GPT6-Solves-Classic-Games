import ClockSupport
import LiveHistoryCut

namespace ClassicGames.Checkers.Wire
open ClassicGames.Retrograde ClassicGames.History

/-- Positions outside the supplied policy make no decisive claim. An
irrelevant high rank lets repeats there pass the guarded reuse check. -/
def liveTable (rows : Support) : Table Position :=
  let outside := (rows.foldl (fun best row => max best row.2.rank) 0)+1
  ⟨(supportTable rows).label,fun p => ((pick rows p).map (·.2.rank)).getD outside⟩

def liveSupportCheck (m : BoardMoves Position) (rows : Support) : Bool :=
  let c := liveTable rows
  rows.all fun (p,_) => terminalMatches m c p &&
    clockAt m (boardArena m).terminal c (supportLead rows) p

theorem support_live_force (m : BoardMoves Position) (rows : Support)
    (ok : liveSupportCheck m rows = true) (s : State Position) (goal : Goal)
    (guard : liveGuard (liveTable rows).rank (supportLead rows) s = true)
    (decisive : (liveTable rows).label s.current = goal.value) :
    Forces (fullArena m) goal (some s) := by
  let c := liveTable rows
  let lead := supportLead rows
  have rowOk {q : Position} {row : Position × Entry} (h : pick rows q = some row) :
      terminalMatches m c q = true ∧ clockAt m (boardArena m).terminal c lead q = true := by
    obtain ⟨hm,hq⟩ := pick_hit h
    have hh := List.all_eq_true.mp ok row hm
    exact by simpa [liveSupportCheck,c,lead,hq,Bool.and_eq_true] using hh
  have absent (q : Position) (h : pick rows q = none) : c.label q = .draw := by
    simp [c,liveTable,supportTable,readSupport,h]
  have plan : ClockPlan m c lead := by
    apply clock_plan_of_check
    intro q
    cases hq : pick rows q with
    | none => simp [clockAt,absent q hq]
    | some row => exact (rowOk hq).2
  have termOk (q : Position) (v : Value) (hn : c.label q ≠ .draw)
      (ht : (boardArena m).terminal q = some v) : c.label q = v := by
    cases hq : pick rows q with
    | none => exact False.elim (hn (absent q hq))
    | some row =>
      have h := (rowOk hq).1
      simpa [terminalMatches,ht] using h
  exact clock_policy_forces_live m c termOk lead plan s goal
    (liveGuard_sound _ _ _ guard) decisive

#print axioms support_live_force
end ClassicGames.Checkers.Wire
