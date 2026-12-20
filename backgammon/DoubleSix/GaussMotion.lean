import DoubleSix.GaussGrowth
import DoubleSix.GaussTaylor
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp

/-! Parameterise one game by the inverse square root of time. At
parameter zero each score branch has first derivative -z and second
derivative j*y in normalized coordinates. -/
namespace DoubleSix.Bell
open Real
noncomputable section

def L (j s : ℝ) := (√(1-j*s^2))⁻¹
def Y (j z y s : ℝ) := (y-z*s)*L j s

def Y₁ (j z y s : ℝ) := v₁ j z (L j s) s (Y j z y s)
def Y₂ (j z y s : ℝ) := v₂ j z (L j s) s (Y j z y s)
def Y₃ (j z y s : ℝ) := v₃ j z (L j s) s (Y j z y s)

variable {j z y s : ℝ}

theorem derivative_L (p : 0 < 1-j*s^2) : HasDerivAt (L j) (j*s*(L j s)^3) s := by
  have m := sqrt_pos.mpr p
  have g := ((((hasDerivAt_id' s).pow 2).const_mul j).const_sub 1).sqrt p.ne'
  refine (g.inv m.ne').congr_deriv ?_
  simp only [L]
  norm_num
  ring

theorem derivative_Y (z y : ℝ) (p : 0 < 1-j*s^2) :
    HasDerivAt (Y j z y) (Y₁ j z y s) s := by
  have g := ((hasDerivAt_id' s).const_mul z).const_sub y
  refine (g.mul (derivative_L p)).congr_deriv ?_
  simp only [Y₁,Y,v₁]
  ring

theorem derivative_Y₁ (z y : ℝ) (p : 0 < 1-j*s^2) :
    HasDerivAt (Y₁ j z y) (Y₂ j z y s) s := by
  have l := derivative_L p
  have c := ((hasDerivAt_id' s).const_mul j).mul (l.pow 2)
  have d := (l.const_mul (-z)).add (c.mul (derivative_Y z y p))
  refine d.congr_deriv ?_
  simp only [Y₁,Y₂,v₁,v₂]
  norm_num
  ring

set_option maxHeartbeats 500000 in
theorem derivative_Y₂ (z y : ℝ) (p : 0 < 1-j*s^2) :
    HasDerivAt (Y₂ j z y) (Y₃ j z y s) s := by
  have l := derivative_L p
  have a := ((hasDerivAt_id' s).const_mul (-2*z*j)).mul (l.pow 3)
  have b := (l.pow 2).const_mul j
  have c := (((hasDerivAt_id' s).pow 2).const_mul (3*j^2)).mul (l.pow 4)
  refine (a.add ((b.add c).mul (derivative_Y z y p))).congr_deriv ?_
  simp only [Y₁,Y₃,v₁,v₃]
  norm_num
  ring

theorem origin (j z y : ℝ) :
    Y j z y 0 = y ∧ Y₁ j z y 0 = -z ∧ Y₂ j z y 0 = j*y := by
  simp [Y,Y₁,Y₂,v₁,v₂,L]

theorem at_score {t : ℝ} (pt : 0 < t) (lead : j < t) (x z : ℝ) :
    Y j z (x/√t) (1/√t) = (x-z)/√(t-j) := by
  have l : 1-j*(1/√t)^2 = (t-j)/t := by
    rw [div_pow,one_pow,sq_sqrt pt.le]
    field_simp
  rw [Y,L,l,sqrt_div (sub_nonneg.mpr lead.le)]
  have a := sqrt_pos.mpr pt
  have b := sqrt_pos.mpr (sub_pos.mpr lead)
  field_simp

#print axioms derivative_Y₂
#print axioms at_score
end
end DoubleSix.Bell
