import DoubleSix.Pascal
import DoubleSix.Interest

/-! Each ordinary award of size j permits j increments of a truncated
series. At stake four the first four increments are paid for by the
intercept, and each subsequent four by the increased exponent. -/
namespace DoubleSix.Pascal

variable {p t : ℝ}

theorem last_term (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℕ) :
    n * (p^n * (1-p)) ≤ 1-p^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have q := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp hu (Nat.le_succ n))
      (sub_nonneg.mpr hu)
    have r := mul_le_mul_of_nonneg_left q (Nat.cast_nonneg (α:=ℝ) n)
    rw [Nat.cast_succ,pow_succ]
    rw [pow_succ] at q r
    linarith only [q,r,ih]

theorem average (hp : 0 ≤ p) (hu : p ≤ 1) {j k : ℕ} (hj : 0 < j) (small : j ≤ k) :
    (1-p^k) / k ≤ (1-p^j) / j := by
  induction k,small using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih =>
    refine le_trans ?_ ih
    have pos : (0:ℝ) < k := Nat.cast_pos.mpr (hj.trans_le hk)
    rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos k)) pos,Nat.cast_succ,pow_succ]
    linarith only [last_term hp hu k]

noncomputable def increment (p : ℝ) := (1-p^6)/6*(1-p^2)

theorem cut (hp : 0 ≤ p) (hu : p ≤ 1) (j : ℕ) :
    0 ≤ 1-p^j := sub_nonneg.mpr (pow_le_one₀ hp hu)

theorem increment_pos (hp : 0 ≤ p) (hu : p ≤ 1) :
    0 ≤ increment p :=
  mul_nonneg (div_nonneg (cut hp hu _) (by norm_num)) (cut hp hu _)

theorem spread (hp : 0 ≤ p) (hu : p ≤ 1) {j : ℕ} (hj : 0 < j) (small : j ≤ 6) :
    j * increment p ≤ (1 - p^j) * (1 - p^2) := by
  have q := (le_div_iff₀ (Nat.cast_pos.mpr hj : (0:ℝ) < j)).mp (average hp hu hj small)
  norm_num only [Nat.cast_ofNat] at q
  unfold increment
  rw [← mul_assoc,mul_comm (j:ℝ)]
  exact mul_le_mul_of_nonneg_right q (cut hp hu _)

theorem gains (hp : 0 ≤ p) (hu : p ≤ 1) (k b : ℕ) {j : ℕ} (hj : 0 < j) (small : j ≤ 6) :
    sum (increment p) k (b+1) - sum (increment p) (k-j) (b+1)
      ≤ (1-p^j)*((1-p^2)*sum (increment p) k b) := by
  have ha := increment_pos hp hu
  rw [← mul_assoc]
  exact (variation ha k b j).trans
    (mul_le_mul_of_nonneg_right (spread hp hu hj small) (nonneg ha _ _))

theorem four (hp : 0 ≤ p) (hu : p ≤ 1) (k b : ℕ) :
    sum (increment p) k (b+1) - (1-p^2)*sum (increment p) k b ≤
    sum (increment p) (k-4) (b+1) := by
  have z := mul_nonneg (cut hp hu 2) (nonneg (increment_pos hp hu) k b)
  linarith only [gains hp hu k b (by decide : 0 < 4) (by decide),
    mul_nonneg (pow_nonneg hp 4) z]

theorem repeat_four (hp : 0 ≤ p) (hu : p ≤ 1) (k b : ℕ) :
    p^2 * sum (increment p) k (b+1) ≤ sum (increment p) (k-4) (b+1) := by
  have q := columns (increment_pos hp hu) k (Nat.le_succ b)
  linarith only [four hp hu k b,mul_le_mul_of_nonneg_left q (cut hp hu 2)]

theorem larger (hp : 0 ≤ p) (hu : p ≤ 1) (k b f : ℕ) :
    p^(2*f) * (sum (increment p) k (b+1) - (1-p^2)*sum (increment p) k b) ≤
    sum (increment p) (k-4*(f+1)) (b+1) := by
  induction f with
  | zero =>
    rw [Nat.mul_zero,pow_zero,one_mul]
    exact four hp hu k b
  | succ f ih =>
    rw [Nat.mul_succ,pow_add,mul_comm (p^(2*f)),mul_assoc,Nat.mul_succ 4 (f+1),
        ← Nat.sub_sub]
    exact (mul_le_mul_of_nonneg_left ih (sq_nonneg p)).trans (repeat_four hp hu _ b)

#print axioms spread
#print axioms gains
#print axioms larger
end DoubleSix.Pascal
