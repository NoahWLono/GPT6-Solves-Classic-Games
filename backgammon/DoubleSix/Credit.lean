import DoubleSix.Spread

/-! Affine units for the score-dependent lower bound. -/
namespace DoubleSix.Pascal
open DoubleSix.Contest

noncomputable def target (t l : ℝ) (k b : ℕ) := l * sum (increment (1/t)) k b

variable {t l : ℝ} {k b : ℕ}

theorem target_pos (ht : 1 ≤ t) (hl : 0 ≤ l) (k b : ℕ) :
    0 ≤ target t l k b :=
  mul_nonneg hl (nonneg (increment_pos (Bernoulli.bounds ht).1 (Bernoulli.bounds ht).2) _ _)

theorem target_mono (ht : 1 ≤ t) (hl : 0 ≤ l) (k : ℕ) :
    Monotone (target t l k) :=
  fun _ _ h => mul_le_mul_of_nonneg_left
    (columns (increment_pos (Bernoulli.bounds ht).1 (Bernoulli.bounds ht).2) k h) hl

noncomputable def balance (t l : ℝ) (k b : ℕ) :=
  target t l k (b+1) - bonus t (target t l k b)

theorem balance_pos (ht : 1 ≤ t) (hl : 0 ≤ l) (k b : ℕ) : 0 ≤ balance t l k b :=
  sub_nonneg.mpr ((bonus_bound ht (target_pos ht hl k b)).2.trans
    (target_mono ht hl k (Nat.le_succ b)))

theorem insured (ht : 1 ≤ t) (l : ℝ) (k b : ℕ) (z : ℝ) :
    balance t l k b * z + bonus t (target t l k b) ≤
    max (target t l k b) ((t^2 * balance t l k b) * z) := by
  have h := insurance ht (balance t l k b + bonus t (target t l k b) / t)
    (target t l k b) z
  rw [slope,add_sub_cancel_right] at h
  exact h

theorem plain_award (ht : 1 ≤ t) (hl : 0 ≤ l) (k b : ℕ)
    {i j : ℕ} (hi : 1 ≤ i) (hij : i ≤ j) (hj : j ≤ 6) :
    balance t l k b * t^i + bonus t (target t l k b) ≤ target t l (k-j) (b+1)*t^j := by
  have ht' := positive ht
  obtain ⟨hp,hu⟩ := Bernoulli.bounds ht
  refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ht hij) (balance_pos ht hl k b)) _) ?_
  have q := mul_le_mul_of_nonneg_left (gains hp hu k b (hi.trans hij) hj) hl
  have e : target t l k (b+1) - target t l (k-j) (b+1) ≤
      (1-1/t^j) * bonus t (target t l k b) := by
    unfold target bonus
    rw [one_div_pow,one_div_pow] at q
    rw [← mul_sub,mul_left_comm (1-1/t^2) l,mul_left_comm (1-1/t^j) l]
    exact q
  have s := mul_le_mul_of_nonneg_right e (pow_pos ht' j).le
  rw [mul_right_comm (1 - 1/t^j),sub_mul (1:ℝ) (1/t^j),one_mul,
    one_div_mul_cancel (pow_pos ht' j).ne'] at s
  unfold balance
  linarith only [s]

theorem large_award (ht : 1 ≤ t) (hl : 0 ≤ l) (k b : ℕ)
    {f : ℕ} (hf : 1 ≤ f) :
    (t^2 * balance t l k b) * t^(2*f) ≤ target t l (k-4*f) (b+1)*t^(4*f) := by
  have ht' := positive ht
  obtain ⟨hp,hu⟩ := Bernoulli.bounds ht
  cases f with
  | zero => omega
  | succ f =>
    have q := mul_le_mul_of_nonneg_left (larger hp hu k b f) hl
    have e : (1/t^(2*f)) * balance t l k b ≤ target t l (k-4*(f+1)) (b+1) := by
      rw [one_div_pow,one_div_pow] at q
      unfold balance target bonus
      rw [mul_left_comm (1-1/t^2) l,← mul_sub,mul_left_comm]
      exact q
    have u := mul_le_mul_of_nonneg_right e (pow_pos ht' (4*(f+1))).le
    rw [mul_right_comm,show 4*(f+1)=2*f+(2+2*(f+1)) by omega,pow_add,
        ← mul_assoc,one_div_mul_cancel (pow_pos ht' _).ne',one_mul,
        pow_add t 2,← mul_assoc,mul_right_comm] at u
    rw [show 4*(f+1)=2*f+(2+2*(f+1)) by omega,pow_add t (2*f)]
    simpa only [pow_add,mul_assoc] using u

#print axioms plain_award
#print axioms large_award
end DoubleSix.Pascal
