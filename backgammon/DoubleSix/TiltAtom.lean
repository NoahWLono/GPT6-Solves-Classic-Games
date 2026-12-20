import DoubleSix.TiltBand
import DoubleSix.Pascal

/-! Near the critical ray, one binomial mass accounts for a whole
term in the integrated lower bound. -/
namespace DoubleSix.Tilt
open DoubleSix.Bernoulli DoubleSix.Contest
variable {r : ℝ} {k n m : ℕ}

theorem balance_slope (lo : 1 ≤ r) (n m : ℕ) :
    (r+1)*slope r (n+1) (m+1) = r*slope r n (m+1) + slope r (n+1) m := by
  have u : (r+1)*bias r = r := (mul_comm _ _).trans (bias_pay lo)
  have v : (r+1)*(1-bias r) = 1 := by linarith only [u]
  unfold slope
  rw [recurrence,mul_add,← mul_assoc,u,← mul_assoc,v,one_mul]

theorem two_terms (lo : 1 ≤ r) (n m : ℕ) :
    bank r n (m+1) = r*(m+1)*slope r n (m+1) - n*slope r (n+1) m := by
  induction n generalizing m with
  | zero => simp [top_row,slope,race]
  | succ n rec =>
    induction m with
    | zero => simp [bank,show slope r (n+1+1) 0 = 0 by simp [slope,race]]
    | succ m ih =>
      have a := bank_balance lo n (m+1)
      rw [rec,ih] at a
      apply mul_left_cancel₀ (show r+1 ≠ 0 by linarith)
      rw [a,Nat.cast_succ,Nat.cast_succ]
      have b := congrArg (r*(m+1+1:ℝ)*·) (balance_slope lo n (m+1))
      have c := congrArg (((n:ℝ)+1)*·) (balance_slope lo (n+1) m)
      dsimp only at b c
      linarith only [b,c]

theorem adjacent_races (p : ℝ) (n m : ℕ) :
    race p n (m+1) - race p (n+1) m =
      ((n+m).choose n:ℝ)*p^n*(1-p)^m := by
  induction n generalizing m with
  | zero => rw [race,(edges _ _).2]; simp
  | succ n rec =>
    induction m with
    | zero => rw [(edges _ _).1,race]; simp
    | succ m ih =>
      rw [recurrence,recurrence p (n+1) m,
        show n+1+(m+1)=n+(m+1)+1 by omega,Nat.choose_succ_succ',Nat.cast_add]
      have h := ih
      rw [show n+1+m=n+(m+1) by omega] at h
      rw [pow_succ,pow_succ]
      have e := rec (m+1)
      rw [pow_succ (1-p)] at e
      rw [pow_succ p] at h
      have k := congrArg (p*·) e
      have l := congrArg ((1-p)*·) h
      dsimp only at k l
      linarith only [k,l]

theorem exact_bank (lo : 1 ≤ r) (n m : ℕ) :
    bank r n (m+1) = (r*(m+1)-n)*slope r n (m+1) +
      n*(((n+m).choose n:ℝ)*bias r^n*(1-bias r)^m) := by
  rw [two_terms lo,← adjacent_races,slope]
  ring

theorem critical_mass (hk : 0 < k) (nk : n ≤ 2^k)
    (center : (n:ℝ) = critical*((m:ℝ)+1)) :
    ((n+m).choose n:ℝ)*bias critical^n*(1-bias critical)^m / 14 ≤ F k n (m+1) := by
  have lm : ((m+1:ℕ):ℝ) ≤ n := by
    rw [center,Nat.cast_succ]
    exact le_mul_of_one_le_left (by positivity) start
  have order : m+1 ≤ n := Nat.cast_le.mp lm
  have h := at_critical hk nk le_rfl order
  rw [exact_bank start,← center,sub_self,zero_mul,zero_add] at h
  apply (div_le_iff₀ (by norm_num : (0:ℝ) < 14)).mpr
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α:=ℝ) |>.mpr (show 0 < n by omega))
  linarith only [h]

#print axioms exact_bank
#print axioms critical_mass
end DoubleSix.Tilt
