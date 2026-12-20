import DoubleSix.Bernoulli
import Mathlib.Data.Nat.Choose.Basic

/-! A positive truncated negative binomial series. Moving k one step
uses the smaller opposing distance at the new k, so this is a different
recurrence from Strips.floorPrice. -/
namespace DoubleSix.Pascal

noncomputable def sum (a : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _+1, 0 => 1
  | k+1, b+1 => sum a k (b+1) + a * sum a (k+1) b
termination_by k b => k+b

variable {a : ℝ}

theorem base (a : ℝ) (k : ℕ) : sum a k 0 = 1 := by
  cases k <;> rw [sum]

theorem as_race (a : ℝ) (k b : ℕ) :
    (1-a)^k * sum a k b = Bernoulli.race (1-a) k (b+1) := by
  induction k generalizing b with
  | zero => simp [sum,Bernoulli.race]
  | succ k rec =>
    induction b with
    | zero => rw [base,mul_one,(Bernoulli.edges _ _).1]
    | succ b ih =>
      rw [sum.eq_3,Bernoulli.recurrence,← rec,← ih,sub_sub_cancel,
          mul_add,mul_left_comm _ a,pow_succ',mul_assoc]

theorem extra (a : ℝ) (k b : ℕ) :
    sum a k (b+1) = sum a k b + ((k+b).choose (b+1):ℝ) * a^(b+1) := by
  induction k generalizing b with
  | zero => simp [sum]
  | succ k rec =>
    induction b with
    | zero =>
      rw [sum.eq_3,base,rec,base,Nat.add_zero,Nat.add_zero,Nat.choose_one_right,
          Nat.choose_one_right,pow_one]
      push_cast
      ring
    | succ b ih =>
      rw [sum.eq_3,rec (b+1)]
      have h := congrArg (a * ·) ih
      dsimp only at h
      rw [mul_add,mul_left_comm a,← pow_succ',show k+1+b=k+(b+1) by omega] at h
      rw [h,← add_assoc,show k+1+(b+1)=k+(b+1)+1 by omega,Nat.choose_succ_succ',
        Nat.cast_add,add_mul]
      rw [sum.eq_3 a k b]
      ring

theorem nonneg (ha : 0 ≤ a) (k b) : 0 ≤ sum a k b := by
  induction b with
  | zero => rw [base]; exact zero_le_one
  | succ b ih =>
    rw [extra]
    exact add_nonneg ih (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha _))

theorem columns (ha : 0 ≤ a) (k : ℕ) : Monotone (sum a k) := by
  apply monotone_nat_of_le_succ
  intro b
  rw [extra]
  exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha _))

theorem rows (ha : 0 ≤ a) (b : ℕ) : Monotone (fun k => sum a k b) := by
  apply monotone_nat_of_le_succ
  intro k
  cases b
  · rw [base,base]
  rw [sum.eq_3]
  exact le_add_of_nonneg_right (mul_nonneg ha (nonneg ha _ _))

theorem variation (ha : 0 ≤ a) (k b j : ℕ) :
    sum a k (b+1) - sum a (k-j) (b+1) ≤ j*a*sum a k b := by
  induction j with
  | zero => simp
  | succ j ih =>
    have step : sum a (k-j) (b+1) - sum a (k-j-1) (b+1) ≤ a * sum a k b := by
      generalize hx : k-j = x
      cases x with
      | zero =>
        rw [Nat.zero_sub,sub_self]
        exact mul_nonneg ha (nonneg ha _ _)
      | succ x =>
        rw [Nat.succ_sub_one,sum.eq_3]
        have u := mul_le_mul_of_nonneg_left (rows ha b (show x+1 ≤ k by omega)) ha
        dsimp only at u
        linarith only [u]
    rw [← Nat.sub_sub,Nat.cast_succ]
    linarith only [ih,step]

#print axioms as_race
#print axioms extra
#print axioms variation
end DoubleSix.Pascal
