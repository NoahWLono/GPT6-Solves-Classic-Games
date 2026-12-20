import DoubleSix.GaussShift
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Uniform logarithmic sensitivity of the Gaussian survival function.
An integral over an interval of length 1/(1+|x|) suffices. -/
namespace DoubleSix.Bell
open Set Real
noncomputable section
variable {σ x y a f : ℝ} (h : 1 ≤ σ)

theorem positive_tail (x : ℝ) : 0 < tail h x := by
  have z := tail_lower h (abs_nonneg x) zero_le_one
  rw [one_mul] at z
  exact (density_pos h _).trans_le (z.trans (down h (le_abs_self x)))

theorem hazard_pos (px : 0 ≤ x) :
    density h x ≤ exp 2 * (1+x) * tail h x := by
  let d := 1/(1+x)
  have r : 0 < 1+x := by linarith
  have p : 0 < d := by unfold d; positivity
  have q : d ≤ 1 := (div_le_one r).mpr (by linarith)
  have a : (1+x)*d = 1 := by unfold d; field_simp
  have b : (x+d)^2 ≤ x^2+4*σ := by
    linarith only [a,mul_le_mul_of_nonneg_left q p.le,h,p]
  have g : (kernel h).g x ≤ exp 2 * (kernel h).g (x+d) := by
    change exp _ ≤ exp 2 * exp _
    rw [← exp_add,exp_le_exp]
    have ps := zero_lt_one.trans_le h
    change -(x^2/(2*σ)) ≤ 2 + -((x+d)^2/(2*σ))
    have l : ((x+d)^2-x^2)/(2*σ) ≤ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [sub_div] at l
    linarith only [l]
  have c : density h x ≤ exp 2 * density h (x+d) := by
    rw [density,density,mul_left_comm (exp 2)]
    exact mul_le_mul_of_nonneg_left g (coef_pos h).le
  refine c.trans ?_
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  have l := mul_le_mul_of_nonneg_left (tail_lower h px p.le) r.le
  rwa [← mul_assoc,a,one_mul] at l

theorem hazard (x : ℝ) : density h x / tail h x ≤ exp 2 * (1+|x|) := by
  rw [div_le_iff₀ (positive_tail h x)]
  have a : density h x = density h |x| := by
    rcases le_total 0 x with p|p
    · rw [abs_of_nonneg p]
    rw [abs_of_nonpos p,density,density,even]
  rw [a]
  exact (hazard_pos h (abs_nonneg x)).trans
    (mul_le_mul_of_nonneg_left (down h (le_abs_self x)) (by positivity))

theorem log_tail (xy : x ≤ y) (w : ℝ) (l : -w ≤ x) (u : y ≤ w) :
    log (tail h x) - log (tail h y) ≤ exp 2 * (1+w) * (y-x) := by
  rcases xy.eq_or_lt with rfl|lt
  · simp
  have der (r : ℝ) : HasDerivAt (fun z => log (tail h z)) (-density h r / tail h r) r :=
    (derivative_tail h r).log (positive_tail h r).ne'
  have c : ContinuousOn (fun z => log (tail h z)) (Icc x y) :=
    fun r _ => (der r).continuousAt.continuousWithinAt
  obtain ⟨r,⟨p,q⟩,e⟩ := exists_hasDerivAt_eq_slope (fun z => log (tail h z))
    (fun z => -density h z / tail h z) lt c (fun z _ => der z)
  rw [eq_div_iff (sub_pos.mpr lt).ne',neg_div,neg_mul] at e
  have rw : |r| ≤ w := abs_le.mpr ⟨l.trans p.le,q.le.trans u⟩
  have m := (hazard h r).trans (mul_le_mul_of_nonneg_left (add_le_add_left rw 1)
    (exp_pos _).le)
  linarith only [e,mul_le_mul_of_nonneg_right m (sub_nonneg.mpr xy)]

theorem log_shift (pa : 0 ≤ a) (l : tail h (x+a) ≤ f) (u : f ≤ tail h (x-a)) :
    |log (f / tail h x)| ≤ exp 2 * (1+(|x|+a)) * a := by
  have p := (positive_tail h _).trans_le l
  have q := (abs_le.mp (le_refl |x|))
  have low := log_tail h (show x ≤ x+a by linarith) (|x|+a) (by linarith) (by linarith)
  have high := log_tail h (show x-a ≤ x by linarith) (|x|+a) (by linarith) (by linarith)
  rw [log_div p.ne' (positive_tail h x).ne',abs_le]
  constructor <;> linarith only [low,high,log_le_log (positive_tail h _) l,log_le_log p u]

#print axioms log_shift
end
end DoubleSix.Bell
