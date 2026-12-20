import DoubleSix.WarpGain

/-! Quantitative smallness conditions inside the cone. -/
namespace DoubleSix.Heat.Warp
open DoubleSix.Bell Real
noncomputable section

structure Zone (k : ℕ) (C e s u q : ℝ) : Prop where
  cost : 1 ≤ C
  positive : 0 < s
  budget : C*(s+|u|) ≤ e
  shift : |q| ≤ e*(s+|u|)
  little : e*((D k:ℝ)+1) ≤ 1/100

namespace Zone
variable {k j : ℕ} {C e s u q y σ : ℝ} (w : Zone k C e s u q)
include w

theorem first : s+|u| ≤ e := (le_mul_of_one_le_left
  (add_nonneg w.positive.le (abs_nonneg _)) w.cost).trans w.budget

theorem pos : 0 < e :=
  (add_pos_of_pos_of_nonneg w.positive (abs_nonneg _)).trans_le w.first

theorem small : e ≤ 1/100 := (le_mul_of_one_le_right w.pos.le
  (le_add_of_nonneg_left (Nat.cast_nonneg _))).trans w.little

theorem scale : 0 ≤ factor C u ∧ factor C u ≤ 2 := by
  have pc := zero_le_one.trans w.cost
  have t : |C*u| ≤ 1/100 := by
    rw [abs_mul,abs_of_nonneg pc]
    linarith only [w.budget,w.small,mul_nonneg pc w.positive.le]
  unfold factor
  constructor <;> linarith only [(abs_le.mp t).1,(abs_le.mp t).2]

theorem size_y (eq : s*y = u+q) : s*(1+|y|) ≤ 2*(s+|u|) := by
  have p := w.positive
  rw [mul_add,mul_one]
  have z : s*|y| = |u+q| := by rw [← eq,abs_mul,abs_of_pos p]
  rw [z]
  linarith only [abs_add_le u q,w.shift,mul_le_mul_of_nonneg_right w.small
    (add_nonneg p.le (abs_nonneg u)),p,abs_nonneg u]

theorem radial (h : 1 ≤ σ) (eq : s*y = u+q) :
    |radiusTerm σ y s| ≤ e := by
  rw [radiusTerm,abs_div,abs_of_pos (by linarith : 0 < 2*σ),div_le_iff₀ (by linarith)]
  rw [abs_mul,abs_of_pos w.positive]
  linarith only [w.size_y eq,w.first,w.positive,mul_le_mul_of_nonneg_left h w.pos.le]

theorem prize (dj : j ≤ D k) :
    |gain C s u j| ≤ 1 := by
  have d : (j:ℝ) ≤ D k := by exact_mod_cast dj
  have pc := zero_le_one.trans w.cost
  have pu := abs_nonneg u
  have ps := w.positive
  have t := add_nonneg ps.le pu
  have s2 : s^2 ≤ (s+|u|)^2 := pow_le_pow_left₀ ps.le (le_add_of_nonneg_right pu) _
  have u2 : u^2 ≤ (s+|u|)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ pu (le_add_of_nonneg_left ps.le) 2
  have b : |s^2-(j:ℝ)*u^2| ≤ ((D k:ℝ)+1)*(s+|u|)^2 := by
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (sq_nonneg s),abs_of_nonneg (by positivity : 0 ≤ (j:ℝ)*u^2)]
    linarith only [s2,mul_le_mul d u2 (sq_nonneg u) (Nat.cast_nonneg _)]
  rw [gain,abs_mul,abs_of_nonneg pc]
  refine (mul_le_mul_of_nonneg_left b pc).trans ?_
  have a : C*((D k:ℝ)+1)*(s+|u|) ≤ 1/100 := by
    linarith only [w.little,mul_le_mul_of_nonneg_right w.budget
      (by positivity : 0 ≤ (D k:ℝ)+1)]
  linarith only [mul_le_mul_of_nonneg_right a t,w.first,w.small]

theorem bounded (p : Bool) (dj : j ≤ D k) :
    |factor C u*z p j + gain C s u j| ≤ 2*(D k:ℝ)+1 := by
  have zd : |z p j| ≤ (D k:ℝ) := by cases p <;> simpa [z] using dj
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg w.scale.1]
  exact add_le_add (mul_le_mul w.scale.2 zd (abs_nonneg _) (by norm_num)) (w.prize dj)

theorem improves (h : 1 ≤ σ) (eq : s*y = u+q) (p : Bool) (pj : 0 < j) (dj : j ≤ D k) :
    let a := gain C s u j
    let r := factor C u
    let t := radiusTerm σ y s
    localPrize h (s*r) y (r*t) p j + s*density h y*(C/4*(s^2+u^2)) ≤
      approximation h j (r*z p j+a) y s := by
  intro a r t
  rw [identity h p j s y C u q eq]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg w.positive.le (density_pos h _).le)
  apply credit (by exact_mod_cast pj) (zero_le_one.trans w.cost) w.positive.le
    (by linarith only [w.small,w.budget])
  · have d : (j:ℝ) ≤ D k := by exact_mod_cast dj
    have e1 : e*j ≤ 1/100 := by
      linarith only [mul_le_mul_of_nonneg_left d w.pos.le,w.little,w.pos]
    linarith only [mul_le_mul_of_nonneg_right e1 (add_nonneg w.positive.le (abs_nonneg u)),
      mul_le_mul_of_nonneg_right w.shift (Nat.cast_nonneg (α:=ℝ) j)]
  have zd : |z p j| ≤ (D k:ℝ) := by cases p <;> simpa [z] using dj
  have bd : |2*r*z p j+a| ≤ 4*(D k:ℝ)+1 := by
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_of_nonneg (mul_nonneg (by norm_num) w.scale.1)]
    exact add_le_add (mul_le_mul (by linarith only [w.scale.2]) zd
      (abs_nonneg _) (by norm_num)) (w.prize dj)
  rw [abs_mul]
  apply (mul_le_mul (w.radial h eq) bd (abs_nonneg _) w.pos.le).trans
  linarith only [w.little,w.pos]

#print axioms improves
end Zone
end
end DoubleSix.Heat.Warp
