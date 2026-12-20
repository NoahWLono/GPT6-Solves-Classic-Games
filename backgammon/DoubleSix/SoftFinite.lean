import DoubleSix.UniformNumbers
import DoubleSix.SoftRates

/-! A finite-score bound using only the dice game comparison.
The estimate no longer contains a count of backgammon positions. -/
namespace DoubleSix.CapRate
open DoubleSix.Surface DoubleSix.Exponential DoubleSix.Contest
open DoubleSix.Boundary DoubleSix.Series Real
noncomputable section

def soft (q : ℕ) : ℝ := 48*4^q
def softError (q n : ℕ) : ℝ := fund (soft q) (q+1) + 3*delta q*n

theorem soft_choice (q : ℕ) :
    Allow (q+1) (delta q) (delta q/2) ∧ 0 < soft q ∧
      (depth (q+1):ℝ) ≤ soft q*(delta q/2) := by
  have ep : 0 < delta q := by unfold delta;positivity
  have enough : log 2 ≤ (2:ℝ)^(q+1)*(delta q/2) := by
    have u := log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    have eq : (2:ℝ)^(q+1)*(delta q/2)=1 := by
      unfold delta
      rw [pow_succ]
      field_simp
    linarith only [u,eq]
  refine ⟨⟨by positivity,by linarith only [ep],?_⟩, by unfold soft;positivity,?_⟩
  · intro a b pa pb
    have w := rental (Nat.succ_pos _) (half_pos ep) enough
      (show delta q/2 ≤ a+2*delta q by linarith only [ep,pa]) (add_nonneg pb (half_pos ep).le)
    rw [show b+delta q/2+delta q/2=b+delta q by ring] at w
    exact w.opening
  refine le_of_eq ?_
  unfold depth soft delta
  push_cast
  rw [pow_add,pow_add,show (4:ℝ)=2^2 by norm_num,pow_right_comm]
  field_simp
  ring

theorem soft_finite (q k n m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    rate k n m - log 2 ≤ cost k n m ∧ cost k n m ≤ rate k n m + softError q n := by
  obtain ⟨ep,one,_,_,_,lim⟩ := data q
  obtain ⟨w,p,size⟩ := soft_choice q
  exact ⟨by linarith only [upper_cost hk n hm],by
    unfold softError
    linarith only [bound hk ep one w p size lim n hm]⟩

theorem standard_of_cap {n m : ℕ} {D : ℝ}
    (up : ∀ k : ℕ, 0 < k → cost k n m ≤ rate k n m + D) :
    MatchRate.cost n m ≤ MatchRate.rate n m + D := by
  by_contra! low
  let δ := MatchRate.cost n m - (MatchRate.rate n m+D)
  have pos : 0 < δ := sub_pos.mpr low
  obtain ⟨i,large⟩ := pow_unbounded_of_one_lt (log 2*n/δ) (by norm_num : (1:ℝ)<2)
  let h := n+m+i+1
  have hp : 0 < h := Nat.succ_pos _
  have near := small_cap hp (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg m)
  have u := up (h+1) (Nat.succ_pos _)
  have tall : h+1 ≤ 2^(h+1) := Nat.lt_two_pow_self.le
  have exactCost : cost (h+1) n m = MatchRate.cost n m := by
    unfold cost MatchRate.cost
    rw [Contest.sufficient (Nat.succ_pos h) (by omega) (by omega)]
  rw [exactCost] at u
  have gap : log 2/2^h*n < δ := by
    rw [div_mul_eq_mul_div,div_lt_iff₀ (by positivity),mul_comm δ]
    exact (div_lt_iff₀ pos).mp (large.trans_le (pow_le_pow_right₀ (by norm_num) (by omega)))
  unfold δ at gap
  linarith only [gap,u,(abs_le.mp near).2]

theorem soft_ordinary (q n m : ℕ) (hm : 0 < m) :
    MatchRate.rate n m - log 2 ≤ MatchRate.cost n m ∧
    MatchRate.cost n m ≤ MatchRate.rate n m + softError q n :=
  ⟨by linarith only [MatchRate.upper_cost n hm],
    standard_of_cap (fun k hk => (soft_finite q k n m hk hm).2)⟩

#print axioms soft_finite
#print axioms soft_ordinary
end
end DoubleSix.CapRate
