import DoubleSix.DanceWait

/-! An exact local test for simultaneous optimal guarantees. -/
namespace DoubleSix.Dance
open Unlimited Full
noncomputable section
variable {j : Bool} (v : Cash.Board.Solution j) {b : Position} (f : Five b)

def agree (b : Position) :=
  mMinus v b = mPlus v b ∧ nMinus v b = nPlus v b ∧ 97*mPlus v b ≤ 86*nMinus v b

include f

theorem ordinary_band (small : 97*mPlus v b ≤ 86*nMinus v b) :
    v.high (ours b false) = rest (nPlus v b) (mMinus v b) := by
  rw [upper_eq v f,upperB,choose]
  apply max_eq_left
  have a := ordered v b
  exact min_le_of_right_le (by unfold after rest;linarith [a.1,a.2])

theorem criterion :
    Cash.saddle (Cash.Board.table j) (ours b false) ↔ agree v b := by
  constructor
  · intro h
    have small : 97*mPlus v b ≤ 86*nMinus v b :=
      le_of_not_gt (fun a => (obstruction v f a).1 h)
    have e := (v.saddle_iff _).mp h
    rw [lower_roll v f,ordinary_band v f small,rest,rest] at e
    have a := ordered v b
    exact ⟨by linarith [a.1,a.2],by linarith [a.1,a.2],small⟩
  rintro ⟨a,c,d⟩
  rw [v.saddle_iff,lower_roll v f,ordinary_band v f d,a,c]

theorem criterion_other :
    Cash.saddle (Cash.Board.table j) (theirs b false) ↔ agree v b := by
  constructor
  · intro s
    have g := other_gap v f
    have e := (v.saddle_iff _).mp s
    rw [gap,gap,e] at g
    exact (criterion v f).mp ((v.saddle_iff _).mpr (le_antisymm (v.order _) (by linarith)))
  intro h
  have a := (v.saddle_iff _).mp ((criterion v f).mpr h)
  have eq : exit j v.low (theirs b false) = exit j v.high (theirs b false) := h.1
  rw [v.saddle_iff,opponent f v.least.1,opponent f v.greatest.1,opposite,names,a,eq]

theorem exact_gap :
    61*gap v (ours b false) =
    max (25*(mPlus v b-mMinus v b)+36*(nPlus v b-nMinus v b))
      (min (61+25*mPlus v b-36*nMinus v b) (97*mPlus v b-86*nMinus v b)) := by
  rw [gap,upper_eq v f,lower_roll v f,upperB,choose,offer]
  unfold after rest
  rw [← max_sub_sub_right, ← min_sub_sub_right, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 61),
    mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 61)]
  congr 1
  · ring
  congr 1 <;> ring

#print axioms criterion
#print axioms criterion_other
#print axioms exact_gap
end
end DoubleSix.Dance
