import DoubleSix.GaussSandwich
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Convert a survival-function enclosure to a relative error in
the quadratic log-price, away from zero normalized deficit. -/
namespace DoubleSix.Bell
open Real
noncomputable section
variable {σ y a d ε f x : ℝ} {h : 1 ≤ σ}

theorem quadratic_low (h : 1 ≤ σ) (px : 0 ≤ x) (xy : x ≤ 2*y) :
    x^2/(2*σ) ≤ 2*y^2 := by
  have p := zero_lt_one.trans_le h
  rw [div_le_iff₀ (by positivity : 0 < 2*σ)]
  linarith only [pow_le_pow_left₀ px xy 2,mul_le_mul_of_nonneg_left h (sq_nonneg y)]

theorem absorb (h : 1 ≤ σ) (large : 2 ≤ coef h*(1+2*y^2))
    (xy : x^2/(2*σ) ≤ 2*y^2) :
    exp (-(4*y^2)) ≤ coef h/2 * exp (-(x^2/(2*σ))) := by
  let r := x^2/(2*σ)
  have u : 1+2*y^2 ≤ exp (4*y^2-r) :=
    (show 1+2*y^2 ≤ (4*y^2-r)+1 by unfold r; linarith only [xy]).trans (add_one_le_exp _)
  have e : 1 ≤ coef h/2*exp (4*y^2-r) := by
    linarith only [large,mul_le_mul_of_nonneg_left u (coef_pos h).le]
  have t := mul_le_mul_of_nonneg_right e (exp_pos (-(4*y^2))).le
  rw [one_mul,mul_assoc,← exp_add,show 4*y^2-r+ -(4*y^2) = -r by ring] at t
  exact t

def Speed (h : 1 ≤ σ) (y d f : ℝ) :=
  (1-d)^2/(2*σ) - log 2/y^2 ≤ -log f/y^2 ∧
  -log f/y^2 ≤ (1+d+1/y)^2/(2*σ) - log (coef h/2)/y^2

theorem prices (py : 2 ≤ y) (pd : 0 ≤ d) (small : d ≤ 1/2)
    (large : 2 ≤ coef h*(1+2*y^2)) (low : ε ≤ exp (-(4*y^2)))
    (ad : a ≤ d*y) (l : tail h (y+a) ≤ f+ε) (u : f ≤ tail h (y-a)+ε) :
    coef h/2 * exp (-(((1+d)*y+1)^2/(2*σ))) ≤ f ∧
    f ≤ 2*exp (-(((1-d)*y)^2/(2*σ))) := by
  have p : 0 ≤ y := by linarith
  have m := mul_nonneg pd p
  have r := mul_le_mul_of_nonneg_right small p
  have e := quadratic_low h (y:=y) (show 0 ≤ (1+d)*y+1 by linarith)
    (by linarith)
  have g := quadratic_low h (y:=y) (show 0 ≤ (1-d)*y by linarith)
    (by linarith)
  constructor
  · have b := (down h (show y+a ≤ (1+d)*y by linarith only [ad])).trans l
    have c := tail_lower h (show 0 ≤ (1+d)*y by linarith) zero_le_one
    rw [one_mul,density] at c
    change coef h*exp (-(((1+d)*y+1)^2/(2*σ))) ≤ _ at c
    linarith only [b,c,low.trans (absorb h large e)]
  have b := down h (show (1-d)*y ≤ y-a by linarith only [ad])
  have c := b.trans (tail_upper h (by linarith))
  have v : ε ≤ exp (-(((1-d)*y)^2/(2*σ))) :=
    low.trans (exp_le_exp.mpr (by linarith only [g,sq_nonneg y]))
  linarith only [u,c,v,exp_pos (-(((1-d)*y)^2/(2*σ)))]

theorem speed (py : 2 ≤ y) (pd : 0 ≤ d) (small : d ≤ 1/2)
    (large : 2 ≤ coef h*(1+2*y^2)) (low : ε ≤ exp (-(4*y^2)))
    (ad : a ≤ d*y) (l : tail h (y+a) ≤ f+ε) (u : f ≤ tail h (y-a)+ε) :
    Speed h y d f := by
  have p : 0 < y := by linarith
  have c := coef_pos h
  have q := zero_lt_one.trans_le h
  obtain ⟨L,R⟩ := prices py pd small large low ad l u
  have a := log_le_log (by positivity) L
  have b := log_le_log (lt_of_lt_of_le (by positivity) L) R
  rw [log_mul (by positivity) (exp_pos _).ne',log_exp] at a b
  constructor
  · have e := div_le_div_of_nonneg_right (neg_le_neg b) (sq_nonneg y)
    exact le_trans (le_of_eq (by field_simp; ring)) e
  have e := div_le_div_of_nonneg_right (neg_le_neg a) (sq_nonneg y)
  exact e.trans_eq (by field_simp; ring)

#print axioms speed
end
end DoubleSix.Bell
