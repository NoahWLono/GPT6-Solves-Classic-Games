import DoubleSix.TiltPost
import DoubleSix.Bernoulli

/-! Sum all the biased race probabilities up to the opponent's score.
Two one-sided differences are multiples of exactly the same probability.
Convexity along each axis handles arbitrary integer awards. -/
namespace DoubleSix.Tilt
open DoubleSix.Bernoulli
noncomputable section
def slope (r : ℝ) := race (bias r)
def bank (r : ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | m+1 => bank r n m + r*slope r n (m+1)

variable {r : ℝ} {n m j : ℕ}

theorem top_row (r : ℝ) (m : ℕ) : bank r 0 m = r*m := by
  induction m with
  | zero => simp [bank]
  | succ m ih => simp [bank,slope,race,ih,mul_add]

theorem left_step (lo : 1 ≤ r) (n m : ℕ) :
    bank r n m = bank r (n+1) m + slope r (n+1) m := by
  induction m with
  | zero => simp [bank,slope,race]
  | succ m ih =>
    rw [bank,ih,bank.eq_2 r (n+1) m]
    have u : (r+1)*bias r = r := (mul_comm _ _).trans (bias_pay lo)
    have v : (r+1)*(1-bias r) = 1 := by linarith only [u]
    have rec : (r+1) * race (bias r) (n+1) (m+1) = r*race (bias r) n (m+1) + race (bias r) (n+1) m := by
      rw [recurrence,mul_add,← mul_assoc,u,← mul_assoc,v,one_mul]
    unfold slope at *
    linarith only [rec]

theorem unit_price (lo : 1 ≤ r) (hi : r ≤ 2) (n m : ℕ) :
    0 ≤ slope r n m ∧ slope r n m ≤ 1 := by
  obtain ⟨h,_,h'⟩ := bias_range lo hi
  refine ⟨le_trans ?_ (right h h' n (Nat.zero_le m)),
    le_trans (left h h' m (Nat.zero_le n)) ?_⟩
  · cases n <;> simp [race]
  simp [race]

theorem bank_cap (lo : 1 ≤ r) (hi : r ≤ 2) (n m : ℕ) :
    0 ≤ bank r n m ∧ bank r n m ≤ r*m := by
  induction m with
  | zero => simp [bank]
  | succ m ih =>
    obtain ⟨p,q⟩ := unit_price lo hi n (m+1)
    have rp := zero_le_one.trans lo
    rw [bank,Nat.cast_succ,mul_add,mul_one]
    exact ⟨add_nonneg ih.1 (mul_nonneg rp p),add_le_add ih.2 (mul_le_of_le_one_right rp q)⟩

theorem bank_lower (lo : 1 ≤ r) (hi : r ≤ 2) (n m : ℕ) :
    r*m-n ≤ bank r n m := by
  induction n with
  | zero => simp [top_row]
  | succ n ih =>
    rw [Nat.cast_succ]
    linarith only [ih,left_step lo n m,(unit_price lo hi (n+1) m).2]

theorem bank_win (lo : 1 ≤ r) (hi : r ≤ 2) (le : j ≤ n) :
    slope r n m*j + bank r n m ≤ bank r (n-j) m := by
  obtain ⟨h,_,h'⟩ := bias_range lo hi
  induction j with
  | zero => simp
  | succ j ih =>
    have up : slope r n m ≤ slope r (n-j) m := left h h' m (Nat.sub_le _ _)
    have v := left_step lo (n-(j+1)) m
    rw [show n-(j+1)+1=n-j by omega] at v
    rw [Nat.cast_succ]
    linarith only [v,ih (by omega),up]

theorem bank_loss (lo : 1 ≤ r) (hi : r ≤ 2) (n m j : ℕ) :
    slope r n m*(-(r*j)) + bank r n m ≤ bank r n (m-j) := by
  obtain ⟨h,_,h'⟩ := bias_range lo hi
  induction j with
  | zero => simp
  | succ j ih =>
    have up : slope r n (m-j) ≤ slope r n m := right h h' n (Nat.sub_le _ _)
    rw [Nat.cast_succ]
    by_cases z : m ≤ j
    · rw [Nat.sub_eq_zero_of_le z] at ih
      rw [Nat.sub_eq_zero_of_le (by omega : m ≤ j+1)]
      linarith only [ih,mul_nonneg (zero_le_one.trans lo) (unit_price lo hi n m).1]
    have v := bank.eq_2 r n (m-(j+1))
    simp only [Nat.succ_eq_add_one] at v
    rw [show m-(j+1)+1=m-j by omega] at v
    linarith only [v,ih,mul_le_mul_of_nonneg_left up (zero_le_one.trans lo)]

theorem bank_balance (lo : 1 ≤ r) (n m : ℕ) :
    (r+1)*bank r (n+1) (m+1) = r*bank r n (m+1) + bank r (n+1) m := by
  linarith only [congrArg (r*·) (left_step lo n (m+1)),bank.eq_2 r (n+1) m]

#print axioms bank_win
#print axioms bank_loss
#print axioms bank_balance
end
end DoubleSix.Tilt
