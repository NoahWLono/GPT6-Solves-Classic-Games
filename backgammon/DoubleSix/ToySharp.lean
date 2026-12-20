import DoubleSix.ToyMatch
import Mathlib.Data.Real.Sqrt

/-! At the smaller root of the comparison discriminant a symmetric
stopping game prevents a stronger universal decay estimate. All
lower guarantees use only logarithmically many visits per game. -/
namespace DoubleSix.Toy
open DoubleSix.Stakes.Split
noncomputable section

def edge : ℝ := (44 - 9*Real.sqrt 6)/20
def horizon (N : ℕ) := 6*((80*N).log2 + 1)
def chance (r : ℝ) (N n m : ℕ) := play r N (horizon N) n m false / (32*N)

theorem sharp : Low edge := by
  have eq := Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)
  have a : 22/9 ≤ Real.sqrt 6 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have b : Real.sqrt 6 ≤ 8/3 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  constructor
  · unfold edge; linarith only [b]
  · unfold edge; linarith only [a]
  unfold disc edge
  linarith only [eq]

theorem cutoff (N : ℕ) : cut N (horizon N+1) ≤ 1/20 := by
  let b := (80*N).log2+1
  have hi : 80*(N:ℝ) ≤ 2^b := by
    exact_mod_cast (Nat.lt_log2_self (n:=80*N)).le
  have small : ((7:ℝ)/8)^(6*b+1) ≤ 1/2^b := by
    rw [pow_succ,pow_mul,← one_pow b,← div_pow]
    exact (mul_le_of_le_one_right (pow_nonneg (by norm_num) _) (by norm_num)).trans
      (pow_le_pow_left₀ (by norm_num) (by norm_num) b)
  apply (mul_le_mul_of_nonneg_right small (by positivity : (0:ℝ) ≤ 4*N)).trans
  rw [one_div,inv_mul_le_iff₀ (by positivity : (0:ℝ) < 2^b)]
  linarith only [hi]

variable {r : ℝ} {N n m u v t : ℕ}
theorem certified (g : Game r N n m) :
    r*m-n+1/20 ≤ 32*(N:ℝ)*chance r N n m := by
  have pos : 0 < N := g.npos.trans_le g.ncap
  unfold chance
  rw [mul_div_cancel₀ _ (by positivity : (32:ℝ)*N ≠ 0)]
  exact positive_credit g (cutoff N) false

theorem ray (g : Low r) (vp : 0 < v) (uv : v ≤ u) (tp : 0 < t) :
    r*v-u ≤ 32*(u:ℝ)*chance r (u*t) (u*t) (v*t) := by
  have sg : Game r (u*t) (u*t) (v*t) :=
    ⟨g,Nat.mul_pos (vp.trans_le uv) tp,Nat.mul_pos vp tp,le_rfl,Nat.mul_le_mul_right t uv⟩
  have h := certified sg
  rw [Nat.cast_mul,Nat.cast_mul] at h
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr tp : (0:ℝ) < t)
  linarith only [h]

theorem no_decay (g : Low r) (vp : 0 < v) (uv : v ≤ u) (small : (u:ℝ) < r*v)
    (C q : ℝ) (one : 1 < q) :
    ∃ t : ℕ, 0 < t ∧ C < chance r (u*t) (u*t) (v*t)*q^t := by
  have d := sub_pos.mpr small
  have up : 0 < (u:ℝ) := Nat.cast_pos.mpr (vp.trans_le uv)
  obtain ⟨i,big⟩ := pow_unbounded_of_one_lt (32*u*C/(r*v-u)) one
  have hi := (div_lt_iff₀ d).mp (big.trans (pow_lt_pow_right₀ one (Nat.lt_succ_self i)))
  have bound := mul_le_mul_of_nonneg_right (ray g vp uv (Nat.succ_pos i))
    (pow_nonneg (zero_le_one.trans one.le) (i+1))
  refine ⟨i+1,Nat.succ_pos _,?_⟩
  apply lt_of_mul_lt_mul_left _ (by positivity : (0:ℝ) ≤ 32*u)
  rw [mul_comm (q ^ i.succ)] at hi
  rw [mul_assoc] at bound
  exact hi.trans_le bound

#print axioms sharp
#print axioms certified
#print axioms no_decay
end
end DoubleSix.Toy
