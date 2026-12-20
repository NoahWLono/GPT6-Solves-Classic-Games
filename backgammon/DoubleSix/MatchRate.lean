import DoubleSix.ExpStable
import DoubleSix.SurfaceStep
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The predicted decay rate for standard matches is the support
function of all successful exponential tests, with zero included.
This file gives the ceiling, the post-Crawford edge and one inclusion
of the zero set. All logarithms in this development are natural. -/
namespace DoubleSix.MatchRate
open DoubleSix.Surface DoubleSix.Exponential DoubleSix.Contest
open DoubleSix.Boundary DoubleSix.Series Real
noncomputable section

def valid (a b : ℝ) := (a=0 ∧ b=0) ∨ Test (exp a) (exp (-b))

theorem bounded {a b : ℝ} (ok : valid a b) : 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b := by
  rcases ok with ⟨rfl,rfl⟩|test
  · exact ⟨le_rfl,zero_le_one,le_rfl⟩
  obtain ⟨t,rt⟩ := law.exists_root.exists
  have hi := (test.below rt).le.trans (law.range rt).2
  exact ⟨(one_lt_exp_iff.mp test.gain).le,exp_le_exp.mp
    (hi.trans (by linarith only [add_one_le_exp 1])),neg_nonpos.mp (exp_le_one_iff.mp test.small)⟩

def family : Family := ⟨valid,Or.inl ⟨rfl,rfl⟩,bounded⟩
def rate (x y : ℝ) := support family x y
def cost (n m : ℕ) := -log (standard n m)

variable {t x y ε : ℝ} {n m : ℕ}

theorem positive (n : ℕ) (hm : 0 < m) : 0 < standard n m := full_pos (Nat.succ_pos _) n hm

theorem zero (px : 0 ≤ x) (py : 0 ≤ y) (low : x ≤ Tilt.critical * y) : rate x y = 0 := by
  refine le_antisymm (maximal ?_) (nn family px py)
  intro a b ok
  rcases ok with ⟨rfl,rfl⟩|test
  · simp [line]
  have x0 := (one_lt_exp_iff.mp test.gain).le
  have r0 := zero_le_one.trans Tilt.start
  have tangent : Tilt.critical * a ≤ b := by
    have w := mul_le_mul_of_nonneg_left (add_one_le_exp a) r0
    linarith only [test.tangent,w,add_one_le_exp (-b)]
  unfold line
  linarith only [mul_le_mul_of_nonneg_right tangent py,mul_le_mul_of_nonneg_left low x0]

theorem upper_cost (n : ℕ) (hm : 0 < m) : rate n m ≤ log 2 + cost n m := by
  have p := positive n hm
  apply maximal
  intro a b ok
  unfold cost line
  rcases ok with ⟨rfl,rfl⟩|test
  · have le : standard n m ≤ 1 := full_le (Nat.succ_pos _) _ _
    have g := log_le_log p (le.trans (by norm_num : (1:ℝ) ≤ 2))
    linarith only [g]
  have w := test.all n hm
  have q : exp (log (standard n m) + n*a + m*(-b)) ≤ exp (log 2) := by
    rw [exp_add,exp_add,exp_log p,exp_nat_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
    exact w
  linarith only [exp_le_exp.mp q]

theorem upper (n : ℕ) (hm : 0 < m) : standard n m ≤ 2 * exp (-(rate n m)) := by
  rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_add,← log_le_iff_le_exp (positive n hm)]
  have hi := upper_cost n hm
  unfold cost at hi
  linarith only [hi]

theorem edge (rt : Root H t) (n : ℕ) (hm : 0 < m) :
    cost n m ≤ log 2 + (n+5) * log t := by
  have tp := zero_lt_one.trans_le rt.1
  have hk := Nat.succ_pos (n+m)
  have g := ((sequence hk).geometric rt n).2
  have w := mul_le_mul_of_nonneg_left (half_price hk n hm) (pow_nonneg tp.le (n+5))
  have a : 1 ≤ (2*t^(n+5)) * standard n m := by
    unfold standard
    linarith only [g,w]
  have e : exp 0 ≤ exp (log 2 + ((n:ℝ)+5)*log t + log (standard n m)) := by
    rw [exp_zero,exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<2),
      show (n:ℝ)+5 = ↑(n+5:ℕ) by push_cast; rfl,exp_nat_mul,exp_log tp,exp_log (positive n hm)]
    exact a
  unfold cost
  linarith only [exp_le_exp.mp e]

theorem nearEdge (rt : Root H t) (ep : 0 < ε) :
    ∃ a b, family.accepts a b ∧ log t ≤ a + ε := by
  by_cases small : log t ≤ ε
  · exact ⟨0,0,family.flat,by simpa using small⟩
  have hi := lt_of_not_ge small
  let a := log t - ε
  have one : 1 < exp a := one_lt_exp_iff.mpr (sub_pos.mpr hi)
  have lt : exp a < t := by
    rw [← exp_log (zero_lt_one.trans_le rt.1),exp_lt_exp]
    exact sub_lt_self _ ep
  have ok := test_exists rt one lt
  refine ⟨a,-log (1-exp a/t),Or.inr ?_,by unfold a; linarith⟩
  rw [neg_neg,exp_log ok.loss]
  exact ok

#print axioms zero
#print axioms upper
#print axioms edge
#print axioms nearEdge
end
end DoubleSix.MatchRate
