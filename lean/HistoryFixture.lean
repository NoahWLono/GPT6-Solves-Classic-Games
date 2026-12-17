import FullExact

namespace ClassicGames.Checkers.HistoryFixture

open History

/-- a1,b2,g7,h8 correspond to 28,24,7,3 in row-major indexing. -/
def pos (red white : Square) (turn : Side) : Position := { twoKings red white with turn }
def s0 := pos 28 3 .red
def s1 := pos 24 3 .white
def s2 := pos 24 7 .red
def s3 := pos 28 7 .white

theorem path01 : (s1,false) ∈ historyMoves s0 := by decide +kernel
theorem path12 : (s2,false) ∈ historyMoves s1 := by decide +kernel
theorem path23 : (s3,false) ∈ historyMoves s2 := by decide +kernel
theorem path30 : (s0,false) ∈ historyMoves s3 := by decide +kernel

def h0 : Trace Position := ⟨s0,[]⟩
def h1 := h0.push s1 false
def h2 := h1.push s2 false
def h3 := h2.push s3 false
def h4 := h3.push s0 false
def h5 := h4.push s1 false
def h6 := h5.push s2 false
def h7 := h6.push s3 false

theorem validLoop : Trace.Legal historyMoves h7 :=
  .advance (.advance (.advance (.advance (.advance (.advance (.advance
    (.init s0) path01) path12) path23) path30) path01) path12) path23

theorem claimWithHistory : Trace.rawClaim historyMoves h7 := by
  apply Or.inr
  refine ⟨(s0,false), path30, ?_⟩
  decide +kernel

theorem noFreshClaim : ¬ Trace.rawClaim historyMoves (⟨s3,[]⟩ : Trace Position) := by
  intro h
  cases h with
  | inl h => exact (by decide : ¬ quietLimit ≤ rawQuiet ([] : List Bool)) h
  | inr h =>
    obtain ⟨⟨p,b⟩, _, hcount⟩ := h
    change (([s3] : List Position).filter (· = p)).length = 2 at hcount
    have hl := List.length_filter_le (fun q : Position => decide (q = p)) [s3]
    rw [hcount] at hl
    simp at hl

#print axioms claimWithHistory
#print axioms noFreshClaim
end ClassicGames.Checkers.HistoryFixture
