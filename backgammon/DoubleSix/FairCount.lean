import DoubleSix.FairRace
import DoubleSix.Pascal

/-! Natural arithmetic witnesses for both match limits. The recurrence
in b is the one used to emit exact dyadic numerators. -/
namespace DoubleSix.Contest
open DoubleSix.Bernoulli

def count (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | b+1 => 2 * count n b + (n+b).choose (b+1)

theorem scaled_count (n b : ℕ) :
    (count n b : ℝ) * (1/2)^b = Pascal.sum (1/2) n b := by
  induction b with
  | zero => rw [count,Nat.cast_one,pow_zero,mul_one,Pascal.base]
  | succ b ih =>
    rw [count,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Pascal.extra,← ih,pow_succ]
    ring

theorem count_value (n b : ℕ) :
    race (1/2) n (b+1) = (count n b : ℝ) / 2^(n+b) := by
  have h := Pascal.as_race (1/2) n b
  rw [show (1:ℝ)-1/2=1/2 by norm_num,← scaled_count] at h
  rw [← h,mul_left_comm,← pow_add,one_div_pow,mul_one_div]

theorem fair_flip (n m : ℕ) (h : 0 < n+m) :
    race (1/2) n m + race (1/2) m n = 1 := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => omega
    | succ m => simp [race]
  | succ n rec =>
    induction m with
    | zero => simp [race]
    | succ m ih =>
      rw [recurrence,recurrence (1/2) m n]
      linarith only [rec (m+1) (by omega), ih (by omega)]

variable {n m k : ℕ}

theorem integer_prices (hk : 0 < k) (hn : 0 < n) (hm : 0 < m) :
    (count n (sixth m-1) : ℝ) / 2^(n+(sixth m-1)) ≤ F k n m ∧
    F k n m ≤ (count (sixth n) (m-1) : ℝ) / 2^(sixth n+(m-1)) := by
  obtain ⟨l,u⟩ := two_sided hk hn hm
  rw [← count_value,← count_value,
    Nat.sub_add_cancel (show 1 ≤ sixth m by unfold sixth; omega),Nat.sub_add_cancel hm]
  exact ⟨by unfold fairRace at l; linarith only [l,fair_flip n (sixth m) (by omega)], u⟩

#print axioms count_value
#print axioms integer_prices
end DoubleSix.Contest
