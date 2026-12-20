import DoubleSix.HeatStar
import Mathlib.Topology.Order.IntermediateValue

/-! The neutral payment for a change of curvature is unique at each
positive scale. The slope lies between one and the largest award. -/
namespace DoubleSix.Heat
open DoubleSix.Cell DoubleSix.Segment Filter Topology Set
noncomputable section

def test (u σ : ℝ) : Prize := fun p j => z p j + u * ((j:ℝ)^2 - σ*j)

variable {k : ℕ} {u σ τ : ℝ}

theorem mirror (k : ℕ) (u σ : ℝ) : H k (test (-u) σ) = - H k (test u σ) := by
  apply exchange
  intro p j
  cases p <;> simp [test,z] <;> ring

theorem continuous_test (u : ℝ) : Continuous (test u) := by
  refine continuous_pi fun p => continuous_pi fun j => ?_
  exact continuous_const.add (continuous_const.mul
    (continuous_const.sub (continuous_id.mul continuous_const)))

theorem dec (k : ℕ) (hu : 0 < u) : StrictAnti (fun σ => H k (test u σ)) := by
  intro a b ab
  have e : H k (test u b) ≤ H k (test u a) + (-(u*(b-a))) := by
    apply near
    intro p j hj _
    have h : (1:ℝ) ≤ j := by exact_mod_cast hj
    have e := mul_le_mul_of_nonneg_left h (mul_pos hu (sub_pos.mpr ab)).le
    unfold test
    linarith only [e]
  dsimp only
  linarith only [e,mul_pos hu (sub_pos.mpr ab)]

theorem neutral (k : ℕ) (hu : 0 < u) :
    ∃ σ : ℝ, σ ∈ Icc 1 (D k:ℝ) ∧ H k (test u σ) = 0 := by
  have pos : 0 ≤ H k (test u 1) := by
    rw [← fair k]
    apply mono
    intro p j hj _
    have h : (1:ℝ) ≤ j := by exact_mod_cast hj
    exact le_add_of_nonneg_right (mul_nonneg hu.le (by nlinarith))
  have neg : H k (test u (D k)) ≤ 0 := by
    rw [← fair k]
    apply mono
    intro p j _ hj
    have h : (j:ℝ) ≤ D k := by exact_mod_cast hj
    exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hu.le
      (sub_nonpos.mpr (by rw [sq]; exact mul_le_mul_of_nonneg_right h (by positivity))))
  have b : (1:ℝ) ≤ D k := by exact_mod_cast (size k).le
  exact intermediate_value_Icc' b ((continuous_H k).comp (continuous_test u)).continuousOn
    (show (0:ℝ) ∈ Icc (H k (test u (D k))) (H k (test u 1)) from ⟨neg,pos⟩)

theorem unique (hu : 0 < u) (e : H k (test u σ) = 0) (f : H k (test u τ) = 0) :
    σ = τ := (dec k hu).injective (e.trans f.symm)

#print axioms neutral
#print axioms unique
end
end DoubleSix.Heat
