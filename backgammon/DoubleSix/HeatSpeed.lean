import DoubleSix.HeatDrift

/-! If the score difference is sublinear, the moving phase is
a vanishing fraction of the actual difference. -/
namespace DoubleSix.Heat
open Real
noncomputable section

def slack (B u : ℝ) := 4*B*√u

variable {B u t x y : ℝ}

theorem phase_ratio (pb : 1 ≤ B) (pu : 0 < u) :
    B*u*(4+log (1/(B*u^2))) ≤ slack B u := by
  have p := sqrt_pos.mpr pu
  have b := zero_lt_one.trans_le pb
  have r : log (1/(B*u^2)) ≤ 4*(1/√u-1) := by
    have e := log_le_sub_one_of_pos (one_div_pos.mpr p)
    have v := log_nonneg pb
    have w := log_sqrt pu.le
    rw [log_div one_ne_zero p.ne',log_one] at e
    rw [log_div one_ne_zero (by positivity),log_one,log_mul b.ne' (by positivity),log_pow]
    push_cast
    linarith only [v,w,e]
  have eq : u*(1/√u) = √u := by field_simp
  unfold slack
  linarith only [mul_le_mul_of_nonneg_left r (mul_pos b pu).le,
    congrArg (fun z : ℝ => B*z) eq]

theorem phase_control (pb : 1 ≤ B) (pt : 0 < t) (px : 0 < x) (xt : x ≤ t)
    (small : slack B (x/t) ≤ 1/2) :
    let y := x/√t
    B*y^2 ≤ t ∧ phase (B*y^2) t / √t ≤ slack B (x/t)*y := by
  intro y
  let u := x/t
  have p : 0 < u := div_pos px pt
  have b := zero_lt_one.trans_le pb
  have r := sqrt_pos.mpr pt
  have m : B*y^2 = B*u*x := by unfold y u; rw [div_pow,sq_sqrt pt.le]; ring
  constructor
  · have le : u ≤ 1 := (div_le_one pt).mpr xt
    have h : u ≤ √u := by nlinarith [sq_sqrt p.le,sqrt_nonneg u]
    have z : B*u ≤ 1 := by
      change 4*B*√u ≤ 1/2 at small
      linarith only [small,mul_le_mul_of_nonneg_left h b.le]
    rw [m]
    exact (mul_le_of_le_one_left px.le z).trans xt
  have ratio : t/(B*y^2) = 1/(B*u^2) := by
    rw [m]
    unfold u
    field_simp
    ring
  unfold phase
  rw [ratio,m]
  change B*u*x*(4+log (1/(B*u^2)))/√t ≤ slack B u*(x/√t)
  rw [← mul_div_assoc (slack B u) x]
  apply div_le_div_of_nonneg_right _ r.le
  linarith only [mul_le_mul_of_nonneg_right (phase_ratio pb p) px.le]

#print axioms phase_control
end
end DoubleSix.Heat
