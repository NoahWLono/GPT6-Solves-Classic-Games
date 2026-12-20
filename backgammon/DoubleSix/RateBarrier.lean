import DoubleSix.MatchRate

/-! The smoothed surface, increased by a linear error budget, gives
a positive lower barrier on the entire match-score quadrant. This
file treats edge scores and the two directions of the local increment. -/
namespace DoubleSix.MatchRate
open DoubleSix.Surface DoubleSix.Exponential DoubleSix.Contest
open DoubleSix.Boundary DoubleSix.Series Real
noncomputable section

variable {K T ε t a b : ℝ} {n m j : ℕ}

def budget (K T ε : ℝ) (n m : ℕ) :=
  K + smooth family T n m + 3*ε*n
def offer (K T ε : ℝ) (n m : ℕ) := exp (-budget K T ε n m)

theorem affordable (hm : 0 < m) :
    offer K T ε n m ≤ standard n m ↔ cost n m ≤ budget K T ε n m := by
  rw [offer,cost,← le_log_iff_exp_le (positive _ hm)]
  constructor <;> intro g <;> linarith only [g]

theorem ahead_bound (t0 : 0 ≤ T) (ep : 0 ≤ ε) (K0 : log 2 ≤ K) (le : n ≤ m)
    (hm : 0 < m) : offer K T ε n m ≤ standard n m := by
  have room : 1/2 ≤ standard n m := by
    by_cases z : n=0
    · norm_num [z,standard,F]
    exact ahead (Nat.succ_pos _) (Nat.pos_of_ne_zero z) le
  have c : log (1/2) ≤ log (standard n m) := log_le_log (by norm_num) room
  rw [log_div one_ne_zero (by norm_num),log_one] at c
  rw [affordable hm,cost,budget]
  have q := Surface.nonneg family t0 (Nat.cast_nonneg n) (Nat.cast_nonneg m)
  linarith only [K0,c,q,mul_nonneg ep (Nat.cast_nonneg n)]

def reserve (T t a b : ℝ) := log 2 + 5*log t + 24*T*b + T*(a^2+b^2)

theorem funded (rt : Root H t) (t0 : 0 ≤ T) (ok : family.accepts a b) :
    log 2 ≤ reserve T t a b := by
  have right := (family.box ok).2.2
  unfold reserve
  linarith only [log_nonneg rt.1,mul_nonneg t0 right,
    mul_nonneg t0 (add_nonneg (sq_nonneg a) (sq_nonneg b))]

theorem edge_bound (rt : Root H t) (t0 : 0 ≤ T) (ep : 0 ≤ ε) (ok : family.accepts a b)
    (close : log t ≤ a+ε) (hm : 0 < m) (le : (m:ℝ) ≤ 24*T) :
    offer (reserve T t a b) T ε n m ≤ standard n m := by
  rw [affordable hm]
  refine (edge rt n hm).trans ?_
  have q := (face ok).worth t0 (Nat.cast_nonneg n) (Nat.cast_nonneg m)
  have z := mul_le_mul_of_nonneg_left le (family.box ok).2.2
  have a0 := mul_le_mul_of_nonneg_right close (Nat.cast_nonneg n)
  unfold bid line at q
  unfold budget reserve
  linarith only [q,z,a0,mul_nonneg ep (Nat.cast_nonneg n)]

theorem win_step (le : j ≤ n) (win : smooth family T ((n:ℝ)-j) m ≤
    smooth family T n m - a*j + ε*j) :
    offer K T ε n m * exp (a+2*ε)^j ≤ offer K T ε (n-j) m := by
  unfold offer budget
  rw [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_sub le]
  linarith only [win]

theorem loss_step (le : j ≤ m) (loss : smooth family T n ((m:ℝ)-j) ≤
    smooth family T n m + b*j + ε*j) :
    offer K T ε n m * exp (-(b+ε))^j ≤ offer K T ε n (m-j) := by
  unfold offer budget
  rw [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_sub le]
  linarith only [loss]

#print axioms ahead_bound
#print axioms edge_bound
#print axioms win_step
#print axioms loss_step
end
end DoubleSix.MatchRate
