import History

namespace ClassicGames.History

/-- The log contains at least `n` turns, and none of its first `n`
entries records capture or advancement of an uncrowned man. -/
def quietPrefix : Nat → List Bool → Prop
  | 0, _ => True
  | n+1, false :: rest => quietPrefix n rest
  | _+1, _ => False

theorem quietPrefix_iff (n : Nat) (log : List Bool) :
    quietPrefix n log ↔ n ≤ rawQuiet log := by
  induction n generalizing log with
  | zero => simp [quietPrefix]
  | succ n ih =>
    cases log with
    | nil => simp [quietPrefix, rawQuiet]
    | cons flag rest =>
      cases flag
      · change quietPrefix n rest ↔ n.succ ≤ (rawQuiet rest).succ
        exact (ih rest).trans Nat.succ_le_succ_iff.symm
      · simp [quietPrefix, rawQuiet]

def everyOther : List Bool → List Bool
  | [] => []
  | [a] => [a]
  | a :: _ :: rest => a :: everyOther rest

@[simp] theorem everyOther_cons (a : Bool) (rest : List Bool) :
    everyOther (a :: rest) = a :: everyOther rest.tail := by cases rest <;> rfl

/-- For alternating turns, testing each player's previous n turns is
exactly testing a most-recent block of 2n plies. -/
theorem quietPrefix_split (n : Nat) (log : List Bool) :
    quietPrefix (2*n) log ↔
      quietPrefix n (everyOther log) ∧ quietPrefix n (everyOther log.tail) := by
  induction n generalizing log with
  | zero => simp [quietPrefix]
  | succ n ih =>
    rw [Nat.mul_succ]
    cases log with
    | nil => simp [quietPrefix, everyOther]
    | cons a tail =>
      cases tail with
      | nil => cases a <;> simp [quietPrefix, everyOther]
      | cons b rest =>
        cases a <;> cases b <;> simp [quietPrefix, everyOther_cons, ih]

/-- In an alternating-turn log the WCDF 40-own-move requirement is
equivalent to the capped 80-ply counter reaching its claim threshold. -/
theorem fortyOwnMoves (log : List Bool) :
    quietLimit ≤ clippedQuiet log ↔
      quietPrefix 40 (everyOther log) ∧ quietPrefix 40 (everyOther log.tail) := by
  rw [clippedQuiet_claim, ← quietPrefix_iff]
  exact quietPrefix_split 40 log

#print axioms fortyOwnMoves

end ClassicGames.History

