import DoubleSix.HeatEntropy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! A sub-Gaussian comparison including variable caps. The exponential
test is with the actual optimal game and is used independently at
each pair of scores. -/
namespace DoubleSix.Heat
open DoubleSix.Contest Real
noncomputable section

variable {k n m : ℕ} {d u : ℝ}

theorem moment (d : ℕ) (u : ℝ) :
    exp (u - d*u^2/2)^d + exp (-u - d*u^2/2)^d ≤ 2 := by
  have h := cosh_le_exp_half_sq (d*u)
  rw [cosh_eq] at h
  rw [← exp_nat_mul,← exp_nat_mul,show (d:ℝ)*(u-d*u^2/2) = d*u-(d*u)^2/2 by ring,
    show (d:ℝ)*(-u-d*u^2/2) = -(d*u)-(d*u)^2/2 by ring,exp_sub,exp_sub,
    ← add_div,div_le_iff₀ (exp_pos _)]
  linarith only [h]

theorem tiny (k : ℕ) (le : u ≤ 1/25) : exp u ≤ Q k := by
  have e : exp u ≤ 25/24 := by
    have m : (24:ℝ)/25 ≤ exp (-u) := by linarith only [le,add_one_le_exp (-u)]
    rw [exp_neg,← one_div,le_div_iff₀ (exp_pos _)] at m
    linarith only [m]
  exact e.trans (by unfold Q; split <;> norm_num)

def gap (k n m : ℕ) := (n:ℝ)-m-buffer k
def volume (k n m : ℕ) := (n:ℝ)+m-buffer k

theorem exponent (up : 0 ≤ u) (ud : u*D k ≤ 1) (small : u ≤ 1/25)
    (hn : 0 < n) (hm : 0 < m) :
    F k n m ≤ exp (-u*gap k n m + D k*u^2/2*volume k n m) := by
  have ap : 1 ≤ exp (u-D k*u^2/2) := one_le_exp_iff.mpr (by
    linarith only [up,mul_le_mul_of_nonneg_left ud up])
  have aq := tiny (u:=u-D k*u^2/2) k (le_trans (sub_le_self _ (by positivity)) small)
  have low : exp (-u-D k*u^2/2) ≤ 1 :=
    exp_le_one_iff.mpr (sub_nonpos.mpr ((neg_nonpos.mpr up).trans (by positivity)))
  have g := capped ap aq (exp_pos _).le low (moment _ _) hn hm
  unfold Cost at g
  rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add] at g
  have l := (le_div_iff₀ (exp_pos _)).mpr g
  rw [← exp_sub] at l
  unfold gap volume buffer
  refine l.trans_eq (congrArg exp ?_)
  ring

theorem chernoff (up : 0 ≤ u) (ud : u*D k ≤ 1) (small : u ≤ 1/25)
    (admissible : u * (D k*volume k n m) ≤ gap k n m)
    (hn : 0 < n) (hm : 0 < m) :
    F k n m ≤ exp (-(u * gap k n m)/2) := by
  refine (exponent up ud small hn hm).trans (exp_le_exp.mpr ?_)
  linarith only [mul_le_mul_of_nonneg_left admissible up]

theorem concentrated (trail : 0 ≤ gap k n m) (hn : 0 < n) (hm : 0 < m) :
    F k n m ≤ exp (-(min (gap k n m / (D k*volume k n m)) (1/25) * gap k n m)/2) := by
  let z := gap k n m / (D k*volume k n m)
  have alt : gap k n m < volume k n m := by
    unfold gap volume
    linarith only [(Nat.cast_pos.mpr hm : (0:ℝ) < m)]
  have p : (0:ℝ) < D k := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (size k))
  have q := trail.trans_lt alt
  have e : z * (D k*volume k n m) = gap k n m := div_mul_cancel₀ _ (mul_pos p q).ne'
  have a : z*(D k:ℝ) ≤ 1 := by
    apply le_of_mul_le_mul_right _ q
    rw [mul_assoc,e,one_mul]
    exact alt.le
  exact chernoff (le_min (div_nonneg trail (mul_pos p q).le) (by norm_num))
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) p.le).trans a) (min_le_right _ _)
    ((mul_le_mul_of_nonneg_right (min_le_left _ _) (mul_pos p q).le).trans e.le) hn hm

#print axioms concentrated
end
end DoubleSix.Heat
