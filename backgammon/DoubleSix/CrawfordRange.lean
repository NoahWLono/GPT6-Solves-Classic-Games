import DoubleSix.MonotoneScore
import DoubleSix.FairRace

/-! During Crawford at most three points can be won. This improves the
upper half of the boundary comparison before the one-cube recurrence
with prizes up to six points is applied. -/
namespace DoubleSix.Contest
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena
open DoubleSix.Coordinate DoubleSix.Series DoubleSix.Boundary

variable {k n : ℕ}

theorem crawford_max (hk : 0 < k) (hn : 0 < n) :
    F k n 1 ≤ P k (n-3) * (1/2) := by
  let v := fun _ : ℕ => P k (n-3)
  have h : Duplex (stage k n 1) (terms v)
      (fun u c _ => u=probability ∧ c=none) unit := by
    constructor
    · intro u
      constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · rintro c d ⟨rfl,rfl⟩ p l
        change probability.eval (settle _ (score n false) p (points none l)) ≤ _
        rw [identity,award _ _ _ _ (pts none l).1]
        cases p
        · have q : points none l ≤ 3 := by simpa [points,stake] using (terminal l).2
          exact (sequence hk).decreases (Nat.sub_le_sub_left q n)
        exact le_rfl
      rintro c d ⟨_,rfl⟩ opt
      change (stage k n 1).canOffer false none = true at opt
      rw [disabled] at opt
      contradiction
    intro u c d _ a
    exact False.elim (Bool.false_ne_true a)
  have g := h.opening (u:=probability) (i:=0) (j:=1/2)
    (by rintro w c d ⟨rfl,_⟩; norm_num [chance]) ⟨rfl,rfl⟩
  rw [price k hn Nat.one_pos,identity] at g
  rw [← law.constant ((sequence hk).positive (n-3)).le]
  exact g

def crawl (n : ℕ) := sixth (n-3) + 1

theorem crawford_both (hk : 0 < k) (hn : 0 < n) :
    (1/2 : ℝ)^n ≤ F k n 1 ∧ F k n 1 ≤ (1/2 : ℝ)^(crawl n) := by
  refine ⟨crawford_halves hk hn, (crawford_max hk hn).trans ?_⟩
  rw [crawl,pow_succ]
  exact mul_le_mul_of_nonneg_right (one_game hk _) (by norm_num)

#print axioms crawford_both
end DoubleSix.Contest
