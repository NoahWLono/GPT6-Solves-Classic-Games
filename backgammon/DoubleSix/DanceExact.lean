import DoubleSix.DanceLocal

/-! Four scalar inputs recover both extremal owned prices for the roller
and both for the opponent. No local uniqueness assumption is required. -/
namespace DoubleSix.Dance
open Unlimited Full Mirror
noncomputable section

def upperB (m M n N : ℝ) := choose (rest N m) M (rest n M)
def lowerB (m M n N : ℝ) := choose (rest n M) m (upperB m M n N)

variable {j : Bool} (v : Cash.Board.Solution j) {b : Position}
def mMinus (b : Position) := exit j v.low (theirs b false)
def nPlus (b : Position) := exit j v.high (ours b false)

theorem opposite : reverse v.low = v.high := by rw [← names v,twice]
variable (f : Five b)
include f

theorem low_eq : v.low (ours b false) =
    choose (rest (nMinus v b) (mPlus v b)) (mMinus v b) (v.high (ours b false)) := by
  have a := owner f v.least.1
  rw [opposite] at a
  exact a

theorem low_bnd : rest (nMinus v b) (mPlus v b) ≤ v.low (ours b false) :=
  (le_max_left _ _).trans_eq (low_eq v f).symm

theorem far_bnd : far (mPlus v b) (nMinus v b) ≤ v.high (ours b false) := by
  by_cases pos : 0 ≤ width (mPlus v b) (nMinus v b)
  · exact (encloses v f (feasible (m_bounds v f).1 pos)).1
  have le : (97*mPlus v b-86*nMinus v b)/61 ≤ 0 := by
    by_contra! t
    exact pos (le_min t.le (by linarith [(m_bounds v f).2.1]))
  rw [far_eq]
  apply le_trans _ ((low_bnd v f).trans (v.order _))
  exact min_le_of_right_le (by unfold after rest;linarith)

theorem upper_eq : v.high (ours b false) =
    upperB (mMinus v b) (mPlus v b) (nMinus v b) (nPlus v b) := by
  have a := owner f v.greatest.1
  rw [names] at a
  refine le_antisymm (a.le.trans (max_le_max le_rfl (less_offer (low_bnd v f)))) ?_
  refine max_le ((le_max_left _ _).trans_eq a.symm) ?_
  rw [← far_eq]
  exact far_bnd v f

theorem lower_eq : v.low (ours b false) =
    lowerB (mMinus v b) (mPlus v b) (nMinus v b) (nPlus v b) := by
  rw [lowerB,← upper_eq v f,low_eq v f]

theorem solve :
    let H := upperB (mMinus v b) (mPlus v b) (nMinus v b) (nPlus v b)
    let L := lowerB (mMinus v b) (mPlus v b) (nMinus v b) (nPlus v b)
    v.high (ours b false) = H ∧ v.low (ours b false) = L ∧
      v.high (theirs b false) = after (mPlus v b) L ∧
      v.low (theirs b false) = after (mMinus v b) H := by
  refine ⟨upper_eq v f,lower_eq v f,?_,?_⟩
  · rw [opponent f v.greatest.1,names,lower_eq v f]
    rfl
  rw [opponent f v.least.1,opposite,upper_eq v f]
  rfl

#print axioms solve
end
end DoubleSix.Dance
