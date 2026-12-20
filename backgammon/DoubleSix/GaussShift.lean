import DoubleSix.HeatModerate

/-! Replace a fixed accuracy in the tail by a horizontal displacement.
The cost of moving by a fixed fraction of 1+|y| is bounded below even
far from the origin, on the scale of a wider Gaussian window. -/
namespace DoubleSix.Bell
open Set Real
noncomputable section
variable {σ x y w d a : ℝ} (h : 1 ≤ σ)

theorem increment (l : x < y) :
    ∃ r ∈ Ioo x y, tail h x - tail h y = density h r * (y-x) := by
  have c : ContinuousOn (tail h) (Icc x y) :=
    fun r _ => (derivative_tail h r).continuousAt.continuousWithinAt
  obtain ⟨r,p,e⟩ := exists_hasDerivAt_eq_slope (tail h) (fun z => -(density h z)) l c
    (fun z _ => derivative_tail h z)
  rw [eq_div_iff (sub_pos.mpr l).ne'] at e
  exact ⟨r,p,by linarith only [e]⟩

theorem room (pw : 1 ≤ w) (bd : |y| ≤ w) (pd : 0 < d) (sm : d ≤ 1/2) :
    d*coef h*exp (-(2*w^2)) ≤ tail h (y+d*w) - tail h (y+2*d*w) := by
  have r := le_mul_of_one_le_right pd.le pw
  obtain ⟨z,⟨l,u⟩,e⟩ := increment h (show y+d*w < y+2*d*w by linarith)
  have p := zero_le_one.trans pw
  have b : |z| ≤ 2*w := by
    rw [abs_le]
    constructor <;> linarith only [l,u,(abs_le.mp bd).1,(abs_le.mp bd).2,
      mul_le_mul_of_nonneg_right sm p,r,pd,pw]
  have v := zero_lt_one.trans_le h
  rw [e,show y+2*d*w-(y+d*w)=d*w by ring,mul_comm (density h z),mul_assoc]
  apply mul_le_mul r _ (by have := coef_pos h; positivity) (mul_nonneg pd.le p)
  unfold density
  apply mul_le_mul_of_nonneg_left _ (coef_pos h).le
  change exp _ ≤ exp (-(z^2/(2*σ)))
  rw [exp_le_exp,neg_le_neg_iff,div_le_iff₀ (by positivity)]
  have g := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at g
  linarith only [g,mul_le_mul_of_nonneg_right h (sq_nonneg w),sq_nonneg w]

theorem absorb_at_scale (pd : 0 < d) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ w : ℝ, 1 ≤ w →
      exp (-(4*(B*w)^2)) ≤ d*coef h*exp (-(2*w^2)) := by
  have p := mul_pos pd (coef_pos h)
  let B := 1+1/(d*coef h)
  have pb : 1 ≤ B := by unfold B; exact le_add_of_nonneg_right (by positivity)
  refine ⟨B,pb,?_⟩
  intro w pw
  have x : 1/(d*coef h) ≤ exp (4*(B*w)^2-2*w^2) := by
    refine le_trans ?_ (add_one_le_exp _)
    have e : 1/(d*coef h) = B-1 := by unfold B; ring
    rw [e,mul_pow]
    have l : 1 ≤ w^2 := by nlinarith
    have r : 1 ≤ B^2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left l (sq_nonneg B),mul_le_mul_of_nonneg_right r (sq_nonneg w)]
  have g := (div_le_iff₀ p).mp x
  have e := mul_le_mul_of_nonneg_right g (exp_pos (-(4*(B*w)^2))).le
  rw [one_mul,mul_right_comm,← exp_add,show 4*(B*w)^2-2*w^2+ -(4*(B*w)^2) = -(2*w^2) by ring,
    mul_comm _ (d*coef h)] at e
  exact e

#print axioms room
#print axioms absorb_at_scale
end
end DoubleSix.Bell
