import DoubleSix.GaussTail

/-! One elementary polynomial decay estimate controls all the
derivatives needed for one-game consistency, including the tails. -/
namespace DoubleSix.Bell
open Real
noncomputable section
variable {σ : ℝ} (h : 1 ≤ σ)

def density (h : 1 ≤ σ) (x : ℝ) := coef h * (kernel h).g x
def budget (h : 1 ≤ σ) := coef h * (12*σ)^3

theorem density_pos (x : ℝ) : 0 < density h x := mul_pos (coef_pos h) ((kernel h).pos x)

theorem budget_pos : 0 < budget h := by
  have p := zero_lt_one.trans_le h
  exact mul_pos (coef_pos h) (by positivity)

theorem decay_six (x : ℝ) : density h x * (1+|x|)^6 ≤ budget h := by
  have p := zero_lt_one.trans_le h
  have t := add_one_le_exp (x^2/(6*σ))
  have s := (div_le_iff₀ (by positivity : 0 < 6*σ)).mp
    (show x^2/(6*σ) ≤ exp (x^2/(6*σ)) - 1 by linarith only [t])
  have small : (1+|x|)^2 ≤ (12*σ)*exp (x^2/(6*σ)) := by
    linarith only [s,h,sq_nonneg (|x|-1),sq_abs x]
  have hi := pow_le_pow_left₀ (sq_nonneg _) small 3
  rw [← pow_mul,mul_pow,← exp_nat_mul] at hi
  norm_num at hi
  rw [show (3:ℝ)*(x^2/(6*σ)) = x^2/(2*σ) by ring] at hi
  unfold density budget
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (coef_pos h).le
  change exp (-(x^2/(2*σ))) * _ ≤ _
  rw [exp_neg,inv_mul_eq_div,div_le_iff₀ (exp_pos _)]
  exact hi

theorem decay (x : ℝ) {n : ℕ} (hn : n ≤ 6) :
    density h x * (1+|x|)^n ≤ budget h :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg x)) hn)
    (density_pos h x).le).trans (decay_six h x)

theorem moment_two (x : ℝ) : density h x * |x|^2 ≤ budget h :=
  (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg x) (le_add_of_nonneg_left zero_le_one) 2)
    (density_pos h x).le).trans (decay h x (by decide))

#print axioms decay
end
end DoubleSix.Bell
