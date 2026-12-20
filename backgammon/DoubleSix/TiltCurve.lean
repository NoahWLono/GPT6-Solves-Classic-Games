import DoubleSix.TiltLower
import Mathlib.Data.Real.Sqrt

/-! A curved lower envelope at critical scores. When the opponent gets
a positive integer award, pay for the lost width by changing the slope.
The square of each point award dominates its size. -/
namespace DoubleSix.Tilt
noncomputable section

def sheet (d h t : ℝ) := t*d + t*(1-t)*h
def width (r : ℝ) (m : ℕ) := r * Real.sqrt ((m-1 : ℕ) : ℝ)

variable {d h g t y r : ℝ} {m a b : ℕ}

theorem tangent (e : d+h = 2*t*h) : sheet d h t = t*(t*h) := by
  unfold sheet
  linarith only [congrArg (t*·) e]

theorem highest (p : 0 ≤ h) (e : d+h = 2*t*h) (u : ℝ) :
    sheet d h u ≤ sheet d h t := by
  unfold sheet
  linarith only [mul_nonneg (sq_nonneg (u-t)) p,congrArg ((u-t)*·) e]

theorem pay_width (p : 0 < h) (le : g ≤ h) (paid : h*(h-g) ≤ y^2)
    (pos : 0 ≤ t) (top : t ≤ 1) (e : d+h = 2*t*h) (loss : 0 ≤ y) :
    ∃ u, 0 ≤ u ∧ u ≤ 1 ∧ sheet d h t - t*y ≤ sheet (d-y) g u := by
  by_cases small : t*h ≤ y
  · refine ⟨0,le_refl _,zero_le_one,?_⟩
    rw [tangent e]
    simp only [sheet,zero_mul,add_zero,sub_nonpos]
    exact mul_le_mul_of_nonneg_left small pos
  let u := t-y/(2*h)
  have link : 2*h*(t-u)=y := by
    unfold u
    rw [sub_sub_cancel,mul_div_cancel₀ _ (by positivity)]
  have lo : 0 ≤ u := by
    unfold u
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity)).mpr
      (by linarith only [small,loss]))
  have hi : u ≤ 1 := (sub_le_self _ (div_nonneg loss (by positivity))).trans top
  refine ⟨u,lo,hi,?_⟩
  have change : sheet (d-y) g u - (sheet d h t - t*y) =
      (t-u)^2*h-u*(1-u)*(h-g) := by
    unfold sheet
    linarith only [congrArg ((t-u)*·) e,congrArg ((t-u)*·) link]
  rw [← sub_nonneg,change,sub_nonneg]
  apply le_of_mul_le_mul_left _ (show 0 < 4*h by positivity)
  have cost := mul_nonneg (sq_nonneg (2*u-1)) (mul_nonneg p.le (sub_nonneg.mpr le))
  linarith only [cost,paid,congrArg (·^2) link]

theorem width_sq (r : ℝ) (m : ℕ) :
    width r m ^ 2 = r^2 * ((m-1 : ℕ) : ℝ) := by
  rw [width,mul_pow,Real.sq_sqrt (by positivity)]

theorem width_pos (lo : 1 ≤ r) (hm : 1 < m) : 0 < width r m := by
  have z : 0 < r := zero_lt_one.trans_le lo
  have h : 0 < m-1 := by omega
  unfold width
  positivity

theorem width_cap (hi : r ≤ 2) (m : ℕ) : width r m ≤ 2*m := by
  apply mul_le_mul hi _ (Real.sqrt_nonneg _) (by norm_num)
  apply (Real.sqrt_le_iff).mpr
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast
    (show m-1 ≤ m^2 from (Nat.sub_le _ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) m))⟩

theorem width_cost (lo : 1 ≤ r) (le : b ≤ a) :
    width r (m-b) ≤ width r m ∧
      width r m * (width r m - width r (m-b)) ≤ (r*a)^2 := by
  have rp : 0 ≤ r := zero_le_one.trans lo
  have less : width r (m-b) ≤ width r m :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
      (Nat.cast_le.mpr (show m-b-1 ≤ m-1 by omega))) rp
  refine ⟨less,?_⟩
  have u : 0 ≤ width r (m-b) := mul_nonneg rp (Real.sqrt_nonneg _)
  have h : ((m-1:ℕ):ℝ) ≤ ((m-b-1:ℕ):ℝ) + (a:ℝ)^2 := by
    have e : a ≤ a^2 := Nat.le_self_pow (by decide : 2 ≠ 0) a
    exact_mod_cast (show m-1 ≤ m-b-1+a^2 by omega)
  rw [mul_pow]
  linarith only [width_sq r m,width_sq r (m-b),mul_nonneg u (sub_nonneg.mpr less),
    mul_le_mul_of_nonneg_left h (sq_nonneg r)]

#print axioms pay_width
#print axioms width_cost
end
end DoubleSix.Tilt
