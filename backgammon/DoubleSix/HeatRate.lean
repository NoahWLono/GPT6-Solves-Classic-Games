import DoubleSix.HeatBand

/-! Quantitative central limit bound, all positive scores.
The constants depend on the cube cap and on the neutral interval. -/
namespace DoubleSix.Heat
open DoubleSix.Contest DoubleSix.Bell DoubleSix.Rational Real
noncomputable section

variable {σ A b t : ℝ} {h : 1 ≤ σ} {k n m : ℕ}

private theorem sqrt_le_self (ht : 1 ≤ t) : √t ≤ t := by
  nlinarith only [sq_sqrt (zero_le_one.trans ht),ht]

def accuracy (B t : ℝ) := B*(1+log t)^2/√t

def Quantitative (k : ℕ) (h : 1 ≤ σ) :=
  ∃ B : ℝ, 0 < B ∧ ∀ n m : ℕ, 0 < n → 0 < m →
    |F k n m - tail h (((n:ℝ)-m)/√((n:ℝ)+m))| ≤ accuracy B ((n:ℝ)+m)

theorem band_parameter (k : ℕ) (ht : 1 ≤ t) :
    ∃ b : ℝ, 1 ≤ b ∧ b^2 = 2*scale k*(1+log t) ∧ tolerance k b ≤ 1/√t := by
  have l := log_nonneg ht
  have e : 1 ≤ 2*scale k*(1+log t) := by
    have s : 1 ≤ 2*scale k := by unfold scale; linarith only [Nat.cast_nonneg (α:=ℝ) (D k)]
    exact one_le_mul_of_one_le_of_one_le s (by linarith)
  have sq := sq_sqrt (zero_le_one.trans e)
  refine ⟨_,by simpa only [sqrt_one] using sqrt_le_sqrt e,sq,?_⟩
  have p := zero_lt_one.trans_le ht
  have q := scale_pos k
  rw [tolerance,sq,mul_comm (2*scale k),mul_div_cancel_right₀ _ (by positivity)]
  have u : exp (-(1+log t)) ≤ exp (-log t) := exp_le_exp.mpr (by linarith only)
  rw [exp_neg (log t),exp_log p,← one_div] at u
  exact u.trans (one_div_le_one_div_of_le (sqrt_pos.mpr p) (sqrt_le_self ht))

theorem quantitative (law : Band k h A) (pa : 1 ≤ A) : Quantitative k h := by
  let W := A*(2*scale k)
  have ps := scale_pos k
  have pw : 0 < W := by unfold W; positivity
  have c := coef_pos h
  let B := 1+W+4*coef h*W
  have pos : 0 < B := by unfold B; positivity
  refine ⟨B,pos,?_⟩
  intro n m hn hm
  let t := time n m
  have ht : 1 ≤ t := by
    unfold t time
    exact_mod_cast (show 1 ≤ n+m by omega)
  have pt := zero_lt_one.trans_le ht
  obtain ⟨b,pb,eq,e⟩ := band_parameter k ht
  have lw : A*b^2 = W*(1+log t) := by rw [eq]; unfold W; ring
  have l := log_nonneg ht
  have one : 1 ≤ (1+log t)^2 := by nlinarith
  have p : 0 ≤ (1+log t)^2 := sq_nonneg _
  suffices val : |F k n m-shifted h 0 n m| ≤ accuracy B t by
    simpa only [shifted,U,t,time,add_zero] using val
  by_cases mt : A*b^2 ≤ t
  · refine (unshifted law pa pb hn hm mt).trans
      ((add_le_add_right e _).trans ?_)
    unfold accuracy
    rw [← add_div,lw]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    have f : (1+log t)*(4+log t) ≤ 4*(1+log t)^2 := by nlinarith
    unfold B
    linarith only [mul_le_mul_of_nonneg_left f (mul_pos c pw).le,mul_nonneg pw.le p,one]
  have low : |F k n m - shifted h 0 n m| ≤ 1 := by
    have a : 0 ≤ shifted h 0 n m := Bell.nonneg h _
    have u : shifted h 0 n m ≤ 1 := Bell.one h _
    rw [abs_le]
    constructor <;> linarith only [a,u,(interval k hn hm).1,(interval k hn hm).2]
  refine low.trans ?_
  rw [accuracy,le_div_iff₀ (sqrt_pos.mpr pt),one_mul]
  refine (sqrt_le_self ht).trans ((le_of_not_ge mt).trans ?_)
  rw [lw]
  refine mul_le_mul (show W ≤ B by unfold B; linarith only [mul_pos c pw])
    (by nlinarith) (by linarith) pos.le

theorem normal_rate (k : ℕ) :
    ∃ σ : ℝ, ∃ h : 1 ≤ σ, σ ≤ D k ∧ RatValue σ ∧ (∃ δ, Stable k σ δ) ∧
      Normal k h ∧ Quantitative k h ∧ ∃ A, 1 ≤ A ∧ Band k h A := by
  obtain ⟨σ,h,high,rat,stable,clt⟩ := central k
  obtain ⟨A,p,law⟩ := band h high stable
  exact ⟨σ,h,high,rat,stable,clt,quantitative law p,A,p,law⟩

#print axioms normal_rate
end
end DoubleSix.Heat
