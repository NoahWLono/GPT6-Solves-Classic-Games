import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity.Basic

/-! Scalar comparison for pass and take under an affine revaluation. -/
namespace DoubleSix.Contest

variable {t : ℝ}

noncomputable def minimum (t : ℝ) := 1/(2*t^5)
noncomputable def tilt (t : ℝ) := (1-1/t)*(1-1/t^2)
noncomputable def bonus (t y : ℝ) := (1-1/t^2)*y
noncomputable def slope (t c y : ℝ) := c - bonus t y / t

theorem positive (h : 1 ≤ t) : 0 < t := zero_lt_one.trans_le h

theorem rate_nonneg (h : 1 ≤ t) : 0 ≤ tilt t :=
  mul_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one h |>.trans one_div_one.le))
    (sub_nonneg.mpr (one_div_le_one_div_of_le zero_lt_one (one_le_pow₀ h) |>.trans one_div_one.le))

variable {c y : ℝ}

theorem bonus_bound (ht : 1 ≤ t) (hy : 0 ≤ y) : 0 ≤ bonus t y ∧ bonus t y ≤ y := by
  have h := positive ht
  have a : 1/t^2 ≤ 1 := by rw [div_le_iff₀ (by positivity),one_mul]; exact one_le_pow₀ ht
  have b : 0 ≤ 1/t^2 := by positivity
  exact ⟨mul_nonneg (sub_nonneg.mpr a) hy,
    (mul_le_mul_of_nonneg_right (show 1-1/t^2 ≤ 1 by linarith) hy).trans (one_mul _).le⟩

theorem slope_bound (ht : 1 ≤ t) (hy : 0 ≤ y) (hc : y ≤ c) :
    0 ≤ slope t c y ∧ slope t c y ≤ c := by
  have h := positive ht
  obtain ⟨p,b⟩ := bonus_bound ht hy
  unfold slope
  exact ⟨sub_nonneg.mpr ((div_le_self p ht).trans (b.trans hc)),
    sub_le_self _ (div_nonneg p h.le)⟩

theorem incline (ht : 1 ≤ t) (hy : 0 ≤ y) (hc : y ≤ c)
    {i j : ℕ} (hi : 1 ≤ i) (hj : i ≤ j) :
    slope t c y * t^i + bonus t y ≤ c * t^j := by
  have h := positive ht
  have low : t ≤ t^i := by simpa only [pow_one] using pow_le_pow_right₀ ht hi
  have p := (bonus_bound ht hy).1
  calc
    _ ≤ slope t c y * t^i + bonus t y/t * t^i := by
      apply add_le_add_left
      exact (div_mul_cancel₀ (bonus t y) h.ne').symm.le.trans
        (mul_le_mul_of_nonneg_left low (div_nonneg p h.le))
    _ = c * t^i := by unfold slope; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht hj) (hy.trans hc)

theorem raised (ht : 1 ≤ t) (hy : 0 ≤ y) (hc : y ≤ c)
    {f : ℕ} (hf : 1 ≤ f) :
    (t^2 * slope t c y) * t^(2*f) ≤ c * t^(4*f) := by
  have h := positive ht
  rw [mul_comm (t^2),mul_assoc,← pow_add]
  exact mul_le_mul (slope_bound ht hy hc).2 (pow_le_pow_right₀ ht (by omega))
    (pow_pos h _).le (hy.trans hc)

theorem insurance (ht : 1 ≤ t) (c y z : ℝ) :
    slope t c y * z + bonus t y ≤ max y ((t^2 * slope t c y) * z) := by
  have h := positive ht
  let p := 1/t^2
  let d := (t^2 * slope t c y) * z
  let M := max y d
  have h1 : 0 ≤ 1-p := by
    apply sub_nonneg.mpr
    rw [show p=1/t^2 from rfl,div_le_iff₀ (by positivity),one_mul]
    exact one_le_pow₀ ht
  have h2 : 0 ≤ p := by unfold p; positivity
  calc
    _ = (1-p)*y+p*d := by
      unfold p d bonus
      field_simp
      ring
    _ ≤ (1-p)*M+p*M := add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) h1)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) h2)
    _ = M := by ring

#print axioms incline
#print axioms raised
#print axioms insurance
end DoubleSix.Contest
