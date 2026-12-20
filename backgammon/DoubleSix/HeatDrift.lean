import DoubleSix.HeatInduction
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The phase costs at least M/t at every step. The same schedule
handles arbitrary point wins and losses and all remaining times. -/
namespace DoubleSix.Heat
open Real
noncomputable section

def phase (M t : ℝ) := M*(4+log (t/M))

variable {M t u b r d : ℝ}

theorem phase_base (pm : 0 < M) (mt : M ≤ t) : 4*M ≤ phase M t := by
  have e := log_nonneg ((one_le_div pm).mpr mt)
  unfold phase
  linarith only [mul_nonneg pm.le e]

theorem phase_payment (pm : 0 < M) (pu : 0 < u) (step : u+1 ≤ t) :
    phase M u ≤ phase M t - M/t := by
  have pt : 0 < t := by linarith
  have g := log_le_sub_one_of_pos (div_pos pu pt)
  rw [log_div pu.ne' pt.ne'] at g
  have r : log u - log t ≤ -(1/t) := by
    refine g.trans ?_
    rw [sub_le_iff_le_add,← neg_div,div_le_iff₀ pt,add_mul,div_mul_cancel₀ _ pt.ne']
    linarith
  unfold phase
  rw [log_div pu.ne' pm.ne',log_div pt.ne' pm.ne']
  rw [show M/t = M*(1/t) by ring]
  linarith only [mul_le_mul_of_nonneg_left r pm.le]

theorem upper_phase (pm : 1 ≤ M) (mt : M ≤ t) :
    phase M t ≤ M*(4+log t) := by
  have m := zero_lt_one.trans_le pm
  rw [phase,log_div (m.trans_le mt).ne' m.ne']
  exact mul_le_mul_of_nonneg_left
    (add_le_add_left (sub_le_self _ (log_nonneg pm)) _) m.le

theorem central_window (pb : 1 ≤ b) (large : 4*b^2 ≤ M) (mt : M ≤ t) :
    b*√t ≤ t/2 := by
  have e : (2*b)^2 ≤ t := by linarith only [large,mt]
  have q : 2*b ≤ √t := by
    simpa only [sqrt_sq (by linarith : 0 ≤ 2*b)] using sqrt_le_sqrt e
  have pt : 0 ≤ t := (sq_nonneg _).trans e
  linarith only [sq_sqrt pt,mul_le_mul_of_nonneg_right q (sqrt_nonneg t)]

theorem lead_window (pb : 1 ≤ b) (large : 4*b^2 ≤ M) (mt : M ≤ t)
    (res : 2*(2*d+r) ≤ M) (n m : ℕ) (nt : (n:ℝ) ≤ d) (eq : t = (n:ℝ)+m) :
    b*√t ≤ (m:ℝ)-n-r := by
  linarith only [central_window pb large mt,mt,res,nt,eq]

theorem back_window (pb : 1 ≤ b) (large : 4*b^2 ≤ M) (mt : M ≤ t)
    (dm : d ≤ M) (n m : ℕ) (mn : (m:ℝ) ≤ M+d) (eq : t = (n:ℝ)+m) :
    b ≤ ((n:ℝ)-m+phase M t)/√t := by
  have pm : 0 < M := by nlinarith
  rw [le_div_iff₀ (sqrt_pos.mpr (pm.trans_le mt))]
  linarith only [central_window pb large mt,pm,mt,dm,mn,eq,phase_base pm mt]

#print axioms phase_payment
#print axioms back_window
end
end DoubleSix.Heat
