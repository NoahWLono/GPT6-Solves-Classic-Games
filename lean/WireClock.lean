import WireCoverage
import ClockTransfer
import Progress

namespace ClassicGames.History
open Retrograde
variable {S : Type} [DecidableEq S]

def clockEdge (lead : S → Nat) (s : S) (pb : S × Bool) : Bool :=
  decide (pb.2 = true ∨ lead pb.1 + 1 ≤ lead s)

def clockAt (moves : BoardMoves S) (term : S → Option Value)
    (c : Table S) (lead : S → Nat) (s : S) : Bool :=
  match c.label s with
  | .draw => true
  | .win => decide (lead s < quietLimit) &&
      ((term s).isSome ||
        (moves s).any (fun pb =>
          decide (c.label pb.1 = .loss ∧ c.rank pb.1 < c.rank s) && clockEdge lead s pb))
  | .loss => decide (lead s < quietLimit) &&
      ((term s).isSome ||
        (moves s).all (fun pb =>
          decide (c.label pb.1 = .win ∧ c.rank pb.1 < c.rank s) && clockEdge lead s pb))

theorem clock_plan_of_check (m : BoardMoves S) (c : Table S) (lead : S → Nat)
    (ok : ∀ p, clockAt m (boardArena m).terminal c lead p = true) : ClockPlan m c lead := by
  constructor
  · intro p hne
    have h := ok p
    cases he : c.label p with
    | draw => contradiction
    | win =>
      simp only [clockAt,he,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.1
    | loss =>
      simp only [clockAt,he,Bool.and_eq_true,decide_eq_true_eq] at h
      exact h.1
  · intro p hn hw
    have h := ok p
    simp only [clockAt,hw,hn,Option.isSome_none,Bool.false_or,Bool.and_eq_true,
      decide_eq_true_eq,List.any_eq_true,clockEdge] at h
    obtain ⟨pb,hm,hvalue,hbudget⟩ := h.2
    exact ⟨pb,hm,hvalue.1,hvalue.2,hbudget⟩
  · intro p hn hl pb hm
    have h := ok p
    simp only [clockAt,hl,hn,Option.isSome_none,Bool.false_or,Bool.and_eq_true,
      decide_eq_true_eq,List.all_eq_true,clockEdge] at h
    obtain ⟨hvalue,hbudget⟩ := h.2 pb hm
    exact ⟨hvalue.1,hvalue.2,hbudget⟩

#print axioms clock_plan_of_check
end ClassicGames.History

namespace ClassicGames.Checkers.Wire

open Retrograde History

def liveMoves : BoardMoves Position := fun p =>
  if has p.board p.turn && has p.board p.turn.other then historyMoves p else []

def leadOf (rows : Rows) (p : Position) : Nat :=
  (rows.get? (encode p)).map (·.lead) |>.getD 80

/-- Run the independent board-only and clock checks over exactly the same
    records. This returns data, not a kernel theorem for the entire file. -/
def checkClockFile (data : ByteArray) : Except String (Nat × Nat × Nat) := do
  unless data.size ≥ 8 && read32 data 0 == 0x344b4843 do
    throw "invalid CHK4 clock-certificate header"
  let (bound, ks, rows) ← parse data
  if ks then throw "unexpected material restriction in clock certificate"
  let (n,e) ← scan bound false rows
  unless coverage rows sqs bound 1 do throw "independent clock-table coverage check failed"
  let tab := table rows
  let lead := leadOf rows
  let mut risk := 0
  for (key, entry) in rows do
    if entry.outcome != .draw then
      let some p := decode key | throw s!"invalid clock key {key}"
      unless clockAt liveMoves terminal tab lead p do throw s!"clock condition failed at {key}"
      risk := max risk entry.lead
  return (n,e,risk)

end ClassicGames.Checkers.Wire
