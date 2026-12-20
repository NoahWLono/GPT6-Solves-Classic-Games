import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A decreasing error reserve. Every completed game spends at least
one point, so it pays for the full Taylor defect even on a single win. -/
namespace DoubleSix.Heat
open Real
noncomputable section

def reserve (C t : ℝ) := 2*C / √t
def defect (C t : ℝ) := C * (1 / √t)^3

variable {C x y u t : ℝ}

theorem radical (hy : 0 < y) (xy : y ≤ x) (step : y^2 + 1 ≤ x^2) :
    (1/x)^3 + 2/x ≤ 2/y := by
  have hx := hy.trans_le xy
  have g : y ≤ 2*x^2*(x-y) := by
    calc
      y ≤ x := xy
      _ ≤ x*(x^2-y^2) := le_mul_of_one_le_right hx.le (by linarith only [step])
      _ = x*(x-y)*(x+y) := by ring
      _ ≤ x*(x-y)*(x+x) := mul_le_mul_of_nonneg_left (by linarith only [xy])
        (mul_nonneg hx.le (sub_nonneg.mpr xy))
      _ = _ := by ring
  field_simp
  rw [div_le_div_iff₀ (by positivity) hy]
  linarith only [mul_le_mul_of_nonneg_right g hx.le]

theorem pays (p : 0 ≤ C) (live : 0 < u) (step : u+1 ≤ t) :
    defect C t + reserve C t ≤ reserve C u := by
  have e := radical (sqrt_pos.mpr live) (sqrt_le_sqrt (show u ≤ t by linarith))
    (by rw [sq_sqrt live.le,sq_sqrt (by linarith : 0 ≤ t)]; exact step)
  unfold defect reserve
  simp only [div_eq_mul_inv] at e ⊢
  linarith only [mul_le_mul_of_nonneg_left e p]

theorem eventually_small {ε : ℝ} (p : 0 ≤ C) (pos : 0 < ε) :
    ∃ N : ℕ, ∀ t : ℝ, N ≤ t → 0 < t → C/√t ≤ ε := by
  obtain ⟨N,b⟩ := exists_nat_gt ((C/ε)^2)
  refine ⟨N,fun t high live => ?_⟩
  rw [div_le_iff₀ (sqrt_pos.mpr live),mul_comm]
  exact (div_le_iff₀ pos).mp
    (by simpa only [sqrt_sq (div_nonneg p pos.le)] using sqrt_le_sqrt (b.le.trans high))

#print axioms pays
end
end DoubleSix.Heat
