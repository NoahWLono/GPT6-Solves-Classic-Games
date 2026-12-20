import DoubleSix.WarpCost

/-! Rescale the neutral quadratic comparison. The positive second
order term from the rescaling pays for the time derivative of x²/t. -/
namespace DoubleSix.Heat.Warp
open DoubleSix.Bell Real
noncomputable section

variable {C u s q e j v σ : ℝ}

def gain (C s u j : ℝ) := C*(s^2-j*u^2)
def factor (C u : ℝ) := 1+2*C*u

theorem credit (pj : 1 ≤ j) (pc : 0 ≤ C) (ps : 0 ≤ s)
    (slack : C*(s+|u|) ≤ 1/8) (tiny : |q| *j ≤ (s+|u|)/100)
    (err : |v| ≤ 1/4) :
    C/4*(s^2+u^2) ≤ gain C s u j * (1+v) + 2*C*(1+C*u)*u*(u+q)*j := by
  have cu : |C*u| ≤ 1/8 := by
    rw [abs_mul,abs_of_nonneg pc]
    linarith only [slack,mul_nonneg pc ps]
  have l : 7/8 ≤ 1+C*u := by linarith only [(abs_le.mp cu).1]
  have r : 1+C*u ≤ 9/8 := by linarith only [(abs_le.mp cu).2]
  have sr : (s+|u|)^2 ≤ 2*(s^2+u^2) := by nlinarith only [sq_abs u,sq_nonneg (s-|u|)]
  have t : |u*q*j| ≤ (s^2+u^2)/50 := by
    have a := zero_le_one.trans pj
    rw [abs_mul,abs_mul,abs_of_nonneg a]
    linarith only [sq_nonneg s,sr,mul_le_mul_of_nonneg_left tiny (abs_nonneg u),mul_nonneg ps (abs_nonneg u)]
  have low : -(s^2+u^2)/50 ≤ u*q*j := by linarith only [(abs_le.mp t).1]
  have a := zero_le_one.trans pj
  have m : (s^2+u^2)/4 ≤ (s^2-j*u^2)*(1+v)+2*(1+C*u)*u*(u+q)*j := by
    linarith only [
      mul_le_mul_of_nonneg_left (abs_le.mp err).1 (sq_nonneg s),
      mul_le_mul_of_nonneg_left (abs_le.mp err).2 (mul_nonneg a (sq_nonneg u)),
      mul_le_mul_of_nonneg_right l (mul_nonneg a (sq_nonneg u)),
      mul_le_mul_of_nonneg_left low (by linarith only [l] : 0 ≤ 1+C*u),
      mul_le_mul_of_nonneg_right r (add_nonneg (sq_nonneg s) (sq_nonneg u)),
      mul_le_mul_of_nonneg_right pj (sq_nonneg u),sq_nonneg u,sq_nonneg s]
  unfold gain
  linarith only [mul_le_mul_of_nonneg_left m pc]

theorem identity (h : 1 ≤ σ) (p : Bool) (j : ℕ) (s y C u q : ℝ) (eq : s*y = u+q) :
    let a := gain C s u j
    let r := factor C u
    let w := radiusTerm σ y s
    approximation h j (r*z p j+a) y s =
      localPrize h (s*r) y (r*w) p j +
        s*density h y*(a*(1+w*(2*r*z p j+a)) + 2*C*(1+C*u)*u*(u+q)*j) := by
  intro a r w
  have pos := zero_lt_one.trans_le h
  rw [← eq]
  unfold w r factor
  unfold approximation localPrize test radiusTerm
  cases p <;> simp only [z,if_true,Bool.false_eq_true,if_false] <;> field_simp <;> ring

#print axioms credit
#print axioms identity
end
end DoubleSix.Heat.Warp
