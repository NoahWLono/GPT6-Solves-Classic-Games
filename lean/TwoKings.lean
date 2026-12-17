import Verifier

namespace ClassicGames.TwoKings

open Retrograde

/-- State (current king square, opposing king square) packed as 32*a+b.
Index 1024 means the player to move has no king after the previous capture.
The 32 overlapping-square indices are padding, not playable positions. -/
abbrev State := Fin 1025

def captured : State := 1024

def squares (s : State) : Nat × Nat := (s.val / 32, s.val % 32)
def pack (a b : Nat) : State := Fin.ofNat' 1025 (32 * a + b)

def coords (a : Nat) : Int × Int :=
  let row := a / 4
  (Int.ofNat row, Int.ofNat (2 * (a % 4) + (row + 1) % 2))

def squareAt (r c : Int) : Option Nat :=
  if 0 ≤ r ∧ r < 8 ∧ 0 ≤ c ∧ c < 8 then
    some (4 * r.toNat + c.toNat / 2)
  else none

def directions : List (Int × Int) := [(-1, -1), (-1, 1), (1, -1), (1, 1)]

def legalMoves (s : State) : List State := Id.run do
  let (a, b) := squares s
  if s = captured ∨ a = b then
    return []
  let (r, c) := coords a
  let steps := directions.filterMap fun (dr, dc) => do
    let n ← squareAt (r+dr) (c+dc)
    if n = b then none else some (pack b n)
  let jumps := directions.filterMap fun (dr, dc) => do
    let n ← squareAt (r+dr) (c+dc)
    if n ≠ b then none else
      let m ← squareAt (r+2*dr) (c+2*dc)
      if m = a then none else some captured
  return if jumps.isEmpty then steps else jumps

def terminal (s : State) : Option Value :=
  if s ≠ captured ∧ (squares s).1 = (squares s).2 then some .draw
  else if (legalMoves s).isEmpty then some .loss else none

def arena : Arena State where
  moves := legalMoves
  terminal := terminal
  nonempty := by
    intro s hs
    unfold terminal at hs
    split at hs
    · contradiction
    · cases hm : legalMoves s with
      | nil => simp [hm] at hs
      | cons t ts => exact ⟨t, by simp [hm]⟩

def states : List State := List.finRange 1025

theorem covered (s : State) : s ∈ states := by
  have h : s.val < states.length := by change _ < (List.finRange _).length; rw [List.length_finRange]; exact s.isLt
  apply List.mem_of_getElem (i := s.val) (h := h)
  apply Fin.ext
  unfold states
  rw [List.getElem_finRange]
  rfl

/-- A missing entry is an unresolved state, interpreted as draw after convergence. -/
abbrev Entries := Array (Option (Value × Nat))

def initial : Entries := states.toArray.map fun s => (terminal s).map (·, 0)

def improve (old : Entries) (round : Nat) : Entries :=
  states.toArray.map fun s =>
    match old[s.val]! with
    | some v => some v
    | none =>
      let successors := (legalMoves s).map fun t => (old[t.val]!).map Prod.fst
      if successors.any (· == some .loss) then some (.win, round)
      else if successors.all (· == some .win) then some (.loss, round)
      else none

def solve : Nat → Nat → Entries → Entries
  | 0, _, old => old
  | fuel+1, round, old =>
      let next := improve old round
      if next == old then next else solve fuel (round+1) next

def entries : Entries := solve 1025 1 initial

def table : Table State where
  label s := ((entries[s.val]!).map Prod.fst).getD .draw
  rank s := ((entries[s.val]!).map Prod.snd).getD 0

def validCheck : Bool := check arena table states

def playable (s : State) : Bool :=
  s != captured && (squares s).1 != (squares s).2

def countsOf (answer : Table State) : Nat × Nat × Nat :=
  states.foldl (fun (w,l,d) s =>
    if playable s then
      match answer.label s with
      | .win => (w+1,l,d)
      | .loss => (w,l+1,d)
      | .draw => (w,l,d+1)
    else (w,l,d)) (0,0,0)

def counts : Nat × Nat × Nat := countsOf table

/-- Encode the computed table as a reproducible little-endian base-32 integer. -/
def certificateCode (answer : Table State) : Nat :=
  states.foldl (fun acc s =>
    let code := match answer.label s with
      | .draw => 0
      | .win => 1 + 2 * answer.rank s
      | .loss => 2 + 2 * answer.rank s
    acc + (code <<< (5*s.val))) 0

-- This proof is parameterized by the result of the decidable scan.
theorem checked_classification (ok : validCheck = true) (s : State) :
    (table.label s = .win ↔ Forces arena .win s) ∧
    (table.label s = .loss ↔ Forces arena .loss s) ∧
    (table.label s = .draw ↔ ¬ Forces arena .win s ∧ ¬ Forces arena .loss s) :=
  classification (valid_of_check covered ok) s

end ClassicGames.TwoKings

def main (args : List String) : IO UInt32 := do
  let result := ClassicGames.TwoKings.validCheck
  if args == ["--dump"] then
    if !result then
      IO.eprintln "certificate rejected"
      return 1
    for s in ClassicGames.TwoKings.states do
      if ClassicGames.TwoKings.playable s then
        let (a,b) := ClassicGames.TwoKings.squares s
        let v := match ClassicGames.TwoKings.table.label s with
          | .win => "W"
          | .loss => "L"
          | .draw => "D"
        IO.println s!"{a},{b},{v}"
    return 0
  else if args == ["--certificate"] then
    if !result then
      IO.eprintln "certificate rejected"
      return 1
    IO.println (ClassicGames.TwoKings.certificateCode ClassicGames.TwoKings.table)
    return 0
  else if !args.isEmpty then
    IO.eprintln "usage: TwoKings [--dump | --certificate]"
    return 2
  IO.println s!"certificate accepted: {result}"
  IO.println s!"two-king board counts (win, loss, draw): {repr ClassicGames.TwoKings.counts}"
  return if result then 0 else 1
