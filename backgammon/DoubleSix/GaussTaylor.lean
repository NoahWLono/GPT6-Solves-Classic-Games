import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The cubic constant need not be sharp. Three applications of
the scalar mean-value theorem suffice on a closed interval. -/
namespace DoubleSix.Bell
open Set
variable {f f₁ f₂ f₃ : ℝ → ℝ} {s C : ℝ}

theorem variation (ps : 0 ≤ s) (d : ∀ t ∈ Icc (0:ℝ) s, HasDerivAt f (f₁ t) t)
    (b : ∀ t ∈ Icc (0:ℝ) s, |f₁ t| ≤ C) : |f s-f 0| ≤ C*s := by
  rcases ps.eq_or_lt with rfl|pos
  · simp
  have c : ContinuousOn f (Icc 0 s) := fun t ht => (d t ht).continuousAt.continuousWithinAt
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f f₁ pos c (fun t ht => d t (Ioo_subset_Icc_self ht))
  rw [sub_zero,eq_div_iff pos.ne'] at e
  rw [← e,abs_mul,abs_of_pos pos]
  exact mul_le_mul_of_nonneg_right (b _ (Ioo_subset_Icc_self hx)) pos.le

theorem quadratic (ps : 0 ≤ s) (p : 0 ≤ C)
    (d : ∀ t ∈ Icc (0:ℝ) s, HasDerivAt f (f₁ t) t)
    (d₁ : ∀ t ∈ Icc (0:ℝ) s, HasDerivAt f₁ (f₂ t) t)
    (d₂ : ∀ t ∈ Icc (0:ℝ) s, HasDerivAt f₂ (f₃ t) t)
    (b : ∀ t ∈ Icc (0:ℝ) s, |f₃ t| ≤ C) :
    |f s - (f 0+s*f₁ 0+s^2/2*f₂ 0)| ≤ C*s^3 := by
  have first (x) (hx : x ∈ Icc (0:ℝ) s) : |f₂ x - f₂ 0| ≤ C*s := by
    have m := Icc_subset_Icc (le_refl (0:ℝ)) hx.2
    exact (variation hx.1 (fun t ht => d₂ t (m ht)) (fun t ht => b t (m ht))).trans
      (mul_le_mul_of_nonneg_left hx.2 p)
  have second (x) (hx : x ∈ Icc (0:ℝ) s) : |f₁ x-x*f₂ 0-f₁ 0| ≤ C*s*s := by
    have m := Icc_subset_Icc (le_refl (0:ℝ)) hx.2
    have h (t) (ht : t ∈ Icc (0:ℝ) x) :
        HasDerivAt (fun y => f₁ y-y*f₂ 0) (f₂ t-f₂ 0) t := by
      exact ((d₁ t (m ht)).sub ((hasDerivAt_id' t).mul_const (f₂ 0))).congr_deriv (by ring)
    have v := variation hx.1 h (fun t ht => first t (m ht))
    simpa only [zero_mul,sub_zero] using v.trans
      (mul_le_mul_of_nonneg_left hx.2 (mul_nonneg p ps))
  have h (t) (ht : t ∈ Icc (0:ℝ) s) :
      HasDerivAt (fun y => f y - y*f₁ 0 - y^2/2*f₂ 0) (f₁ t-t*f₂ 0-f₁ 0) t := by
    have r := (((hasDerivAt_id' t).pow 2).div_const 2).mul_const (f₂ 0)
    refine (((d _ ht).sub ((hasDerivAt_id' t).mul_const (f₁ 0))).sub r).congr_deriv ?_
    norm_num
    ring
  have v := variation ps h second
  norm_num at v
  rw [show f s - (f 0+s*f₁ 0+s^2/2*f₂ 0) = f s-s*f₁ 0-s^2/2*f₂ 0-f 0 by ring,
    show C*s^3=C*s*s*s by ring]
  exact v

#print axioms quadratic
end DoubleSix.Bell
