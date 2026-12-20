import DoubleSix.ScoreCeiling
import DoubleSix.Bernoulli

/-! A constant-bias best-of-series upper bound in the standard game,
including Crawford. No restriction to small awards in the Bernoulli
calculation, and no numerical hypothesis on the opening. -/
namespace DoubleSix.Contest
open DoubleSix.Series DoubleSix.Boundary

variable {k n m : ℕ} {t : ℝ}

theorem post_halves (hk : 0 < k) (n : ℕ) : (1/2 : ℝ)^n ≤ P k n := by
  induction n with
  | zero => rw [pow_zero,(sequence hk).base]
  | succ n ih =>
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/2)).trans
      ((sequence hk).half n ((sequence hk).positive n).le)

theorem crawford_halves (hk : 0 < k) (hm : 0 < m) : (1/2 : ℝ)^m ≤ F k m 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [pow_succ]
  exact (mul_le_mul_of_nonneg_right (post_halves hk i) (by norm_num : (0:ℝ) ≤ 1/2)).trans
    (crawford_prev hk (Nat.succ_pos i))

theorem race_bound (hk : 0 < k) (ht : Root H t) (n : ℕ) (hm : 0 < m) :
    F k n m ≤ Bernoulli.race (1/t) n m := by
  have h := zero_lt_one.trans_le ht.1
  obtain ⟨lo,hi⟩ := Bernoulli.bounds ht.1
  have mono := Bernoulli.right lo hi
  induction m using Nat.strong_induction_on generalizing n with
  | h m im =>
    induction n using Nat.strong_induction_on with
    | h n ino =>
      by_cases a : n=0
      · simp [a,F,Bernoulli.race]
      by_cases b : m=1
      · subst m
        rw [(Bernoulli.edges _ _).1,one_div,inv_pow,← one_div]
        exact (crawford_le hk (by omega)).trans ((le_div_iff₀ (pow_pos h n)).mpr
          (by rw [mul_comm]; exact ((sequence hk).geometric ht n).1))
      by_cases c : n=1
      · subst n
        rw [(Bernoulli.edges _ _).2]
        have u : 1 - 1/t ≤ (1:ℝ)/2 := by
          linarith [one_div_le_one_div_of_le h (law.range ht).2]
        have p := (pow_le_pow_left₀ (sub_nonneg.mpr hi) u m).trans (crawford_halves hk hm)
        linarith only [p,flip k Nat.one_pos hm]
      cases m with
      | zero => omega
      | succ s =>
        let R := Bernoulli.race (1/t)
        have f : 0 ≤ R n s := by
          have u := mono n (Nat.zero_le s)
          cases n with
          | zero => simp [R,Bernoulli.race]
          | succ n => simpa [R,Bernoulli.race.eq_2] using u
        have q := upper_price hk (show 1 < n by omega) (show 1 < s+1 by omega)
          (fun j => t^j) (R n (s+1)-R n s) (R n s)
          (sub_nonneg.mpr (mono _ (Nat.le_succ _))) f
          (fun j hj _ => (ino (n-j) (by omega)).trans (Bernoulli.affine ht.1 n s j))
          (fun j hj hs => (im (s+1-j) (by omega) n (by omega)).trans
            (mono n (show s+1-j ≤ s by omega)))
        rw [show H (fun j => t^j) = 1 from ht.2,mul_one,sub_add_cancel] at q
        exact q

#print axioms race_bound
end DoubleSix.Contest
