import DoubleSix.HeatDrift
import DoubleSix.HeatExponential
import DoubleSix.GaussSandwich

/-! Outside the central comparison window either one player's match
chance or the trial Gaussian tail is below the target precision. -/
namespace DoubleSix.Heat
open DoubleSix.Contest DoubleSix.Bell Real
noncomputable section

def scale (k : ℕ) : ℝ := D k+25
def tolerance (k : ℕ) (b : ℝ) := exp (-(b^2/(2*scale k)))

variable {k n m : ℕ} {b M t σ : ℝ} {h : 1 ≤ σ}

theorem scale_pos (k : ℕ) : 0 < scale k := by unfold scale; positivity

theorem exterior (h : 1 ≤ σ) (high : σ ≤ D k) (pb : 0 ≤ b) :
    tail h b ≤ tolerance k b := by
  have v := exp_pos (-(b^2/(2*σ)))
  refine (tail_upper h pb).trans ((show exp (-(b^2/(2*σ)))/2 ≤ exp (-(b^2/(2*σ)))
    by linarith only [v]).trans (exp_le_exp.mpr (neg_le_neg ?_)))
  exact div_le_div_of_nonneg_left (sq_nonneg _) (by linarith) (by unfold scale; linarith)

theorem far (pb : 0 ≤ b) (pt : 0 < t) (bt : b*√t ≤ t)
    (g : b*√t ≤ gap k n m) (v : volume k n m ≤ t)
    (hn : 0 < n) (hm : 0 < m) : F k n m ≤ tolerance k b := by
  let u := b/(scale k * √t)
  have p := scale_pos k
  have a : 0 ≤ u := by unfold u; positivity
  have r : u*scale k*t = b*√t := by
    have z := sqrt_pos.mpr pt
    unfold u
    field_simp
    rw [show b * √t * (scale k * √t) = b * scale k * (√t)^2 by ring, sq_sqrt pt.le]
  have small : u*scale k ≤ 1 := by
    apply le_of_mul_le_mul_right _ pt
    rw [one_mul,r]
    exact bt
  have d : u*D k ≤ 1 := (mul_le_mul_of_nonneg_left
    (show (D k:ℝ) ≤ scale k by unfold scale; linarith) a).trans small
  have tiny : u ≤ 1/25 := by
    unfold scale at small
    linarith only [small,mul_nonneg a (Nat.cast_nonneg (α:=ℝ) (D k))]
  have big : u*(D k*volume k n m) ≤ gap k n m := by
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left v (by positivity : 0 ≤ u*D k)).trans ?_
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (show (D k:ℝ) ≤ scale k by unfold scale; linarith) a) pt.le).trans ?_
    exact r.le.trans g
  have e : u*(b*√t) = b^2/scale k := by
    have z := sqrt_pos.mpr pt
    unfold u
    field_simp
    ring
  refine (chernoff a d tiny big hn hm).trans (exp_le_exp.mpr ?_)
  rw [show b^2/(2*scale k) = b^2/scale k/2 by ring,← e]
  linarith only [mul_le_mul_of_nonneg_left g a]

theorem secure (pb : 1 ≤ b) (large : 4*b^2 ≤ M) (mt : M ≤ time n m)
    (g : b*√(time n m) ≤ (m:ℝ)-n-buffer k)
    (hn : 0 < n) (hm : 0 < m) :
    1 ≤ F k n m + tolerance k b := by
  have p : 0 < time n m := by unfold time; positivity
  have v : volume k m n ≤ time n m := by
    unfold volume time
    linarith only [Nat.cast_nonneg (α:=ℝ) (buffer k)]
  have r := far (zero_le_one.trans pb) p ((central_window pb large mt).trans (by linarith))
    (show b*√(time n m) ≤ gap k m n from g) v hm hn
  linarith only [Contest.flip k hn hm,r]

#print axioms secure
end
end DoubleSix.Heat
