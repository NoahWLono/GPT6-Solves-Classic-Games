import WireClock

namespace ClassicGames.Checkers.Wire

open ClassicGames.Retrograde ClassicGames.History

/-- A partial decisive-strategy certificate. Omitted states do not claim a
    result; a winning row needs one witness and a losing row all replies. -/
abbrev Support := List (Position × Entry)

def pick (rows : Support) (p : Position) : Option (Position × Entry) :=
  rows.find? fun a => decide (a.1 = p)

def readSupport (rows : Support) (p : Position) : Entry :=
  ((pick rows p).map Prod.snd).getD ⟨.draw,0,0⟩

def supportTable (rows : Support) : Table Position :=
  ⟨fun p => (readSupport rows p).outcome, fun p => (readSupport rows p).rank⟩

def supportLead (rows : Support) : Position → Nat := fun p => (readSupport rows p).lead

def terminalMatches (m : BoardMoves Position) (c : Table Position) (p : Position) : Bool :=
  match (boardArena m).terminal p with
  | none => true
  | some v => decide (c.label p = v)

def supportCheck (m : BoardMoves Position) (rows : Support) : Bool :=
  let c := supportTable rows
  rows.all fun (p,_) => terminalMatches m c p &&
    clockAt m (boardArena m).terminal c (supportLead rows) p

theorem pick_hit {rows : Support} {p : Position} {row : Position × Entry}
    (h : pick rows p = some row) : row ∈ rows ∧ row.1 = p := by
  exact ⟨List.mem_of_find?_eq_some h, of_decide_eq_true (List.find?_some
    (p := fun a : Position × Entry => decide (a.1 = p)) h)⟩

theorem support_force (m : BoardMoves Position) (rows : Support)
    (ok : supportCheck m rows = true) (p : Position) (goal : Goal)
    (decisive : (supportTable rows).label p = goal.value) :
    Forces (fullArena m) goal (some (initial p)) := by
  let c := supportTable rows
  let lead := supportLead rows
  have rowOk {q : Position} {row : Position × Entry} (h : pick rows q = some row) :
      terminalMatches m c q = true ∧ clockAt m (boardArena m).terminal c lead q = true := by
    obtain ⟨hm,hq⟩ := pick_hit h
    have hh := List.all_eq_true.mp ok row hm
    exact by simpa [supportCheck,c,lead,hq,Bool.and_eq_true] using hh
  have plan : ClockPlan m c lead := by
    apply clock_plan_of_check
    intro q
    cases hq : pick rows q with
    | none =>
      have hc : c.label q = .draw := by simp [c,supportTable,readSupport,hq]
      simp [clockAt,hc]
    | some row => exact (rowOk hq).2
  have termOk (q : Position) (v : Value) (hn : c.label q ≠ .draw)
      (ht : (boardArena m).terminal q = some v) : c.label q = v := by
    cases hq : pick rows q with
    | none =>
      simp [c,supportTable,readSupport,hq] at hn
    | some row =>
      have h := (rowOk hq).1
      simpa [terminalMatches,ht] using h
  have hne : c.label p ≠ .draw := by
    change (supportTable rows).label p ≠ .draw
    rw [decisive]
    cases goal <;> decide
  exact clock_policy_forces_of_terminals m c termOk lead plan (initial p) goal
    (quietInitial c.rank lead p (plan.safe p hne)) decisive

#print axioms support_force
end ClassicGames.Checkers.Wire
