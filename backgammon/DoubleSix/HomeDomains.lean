import DoubleSix.HomeSpeed

/-! Chunk the checks of the column digits and coverage witnesses too.
This bounds peak kernel reduction memory in the final assembly. -/
namespace DoubleSix.Endgame.Steps
open DoubleSix.Lanes

variable (w : Steps) (b q : Nat) (col : Nat → Nat) (p lo n : Nat)

def domain :=
  ∀ i < n, Fits b w.n (2*q) (col (lo+i)) ∧ w.growth p (lo+i)

instance : Decidable (w.domain b q col p lo n) := by unfold domain; infer_instance

variable {w b q col p lo n} {t : Nat}
theorem domain.append (a : w.domain b q col p lo n) (r : w.domain b q col p (lo+n) t) :
    w.domain b q col p lo (n+t) := by
  intro i hi
  by_cases k : i < n
  · exact a i k
  have g := r (i-n) (by omega)
  rwa [show lo+n+(i-n)=lo+i by omega] at g

theorem columns (all : w.domain b q col p 0 (w.n+1))
    (h : 0 < q ∧ 36*(2*q) < 2^b ∧ col 0 = broadcast b w.n (2*q)) :
    (w.sheet b q col).Columns := by
  refine ⟨h.1,h.2.1,h.2.2,?_⟩
  intro i hi
  have r := (all i hi).1
  rw [Nat.zero_add] at r
  exact r

theorem coverage (all : w.domain b q col p 0 (w.n+1)) (h : w.side 0 = []) :
    w.Reach p := by
  refine ⟨h,?_⟩
  intro i hi
  simpa only [Nat.zero_add] using (all i hi).2

#print axioms columns
#print axioms coverage
end DoubleSix.Endgame.Steps
