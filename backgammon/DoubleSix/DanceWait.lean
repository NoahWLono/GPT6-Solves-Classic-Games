import DoubleSix.DanceCenter

/-! The lower guarantee with an owned cube always attains the roll branch.
A boardwise cubeless comparison excludes the saturated exception. -/
namespace DoubleSix.Dance
open Unlimited Full
noncomputable section
variable {j : Bool} (v : Cash.Board.Solution j) {b : Position} (f : Five b)

theorem cross_rights (b : Position) : v.high (theirs b false) ≤ v.low (ours b false) :=
  ((Premium.sandwiches j v.greatest.1).1.trans
    (Premium.sandwiches j v.least.1).2) (b,false,none)

theorem no_early_offer {m M x y l : ℝ} (mm : m ≤ M) (cap : M ≤ 3) (ord : y ≤ x)
    (floor : after M y ≤ y) (price : y = choose l m x) (high : offer M l ≤ x) :
    y = l := by
  by_contra neq
  have low : l < y := lt_of_le_of_ne ((le_max_left _ _).trans_eq price.symm) (Ne.symm neq)
  have wt : y ≤ 2*after m x := by
    unfold choose at price
    rcases le_total (offer m x) l with a|a
    · exact (neq (price.trans (max_eq_left a))).elim
    exact (price.trans (max_eq_right a)).le.trans (min_le_right _ _)
  unfold offer at high
  unfold after at floor wt high
  rcases le_total 1 (2*((11*M-25*l)/36)) with a|a
  · rw [min_eq_left a] at high
    linarith
  rw [min_eq_right a] at high
  linarith

theorem ordered (b : Position) : mMinus v b ≤ mPlus v b ∧ nMinus v b ≤ nPlus v b :=
  ⟨exit_mono j v.order _,exit_mono j v.order _⟩

include f

theorem lower_roll :
    v.low (ours b false) = rest (nMinus v b) (mPlus v b) := by
  have c := cross_rights v b
  rw [opponent f v.greatest.1,names] at c
  have h := far_bnd v f
  rw [far_eq] at h
  exact no_early_offer (ordered v b).1 (m_bounds v f).2.1 (v.order _) c (low_eq v f) h

theorem upper_other :
    v.high (theirs b false) = rest (mPlus v b) (nMinus v b) := by
  rw [opponent f v.greatest.1,names,lower_roll v f]
  unfold after mPlus rest
  ring

theorem waits_for_roll : v.low (ours b false) = R j v.low (ours b false) := by
  have r : R j v.low (ours b false) =
      after (nMinus v b) (v.high (theirs b false)) := by
    have t := rolls (j:=j) f v.low (some false)
    rw [opposite] at t
    exact t
  rw [lower_roll v f,r,upper_other v f]
  unfold rest after
  ring

#print axioms lower_roll
#print axioms upper_other
#print axioms waits_for_roll
end
end DoubleSix.Dance
