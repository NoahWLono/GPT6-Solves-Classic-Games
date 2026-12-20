import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The probability of winning a series of single-point games at a
constant per-game chance p. At p = 1/t, one affine function simultaneously
dominates all rewards indexed by an arbitrary positive point award. -/
namespace DoubleSix.Bernoulli

noncomputable def race (p : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | _+1, 0 => 0
  | n+1, m+1 => p*race p n (m+1) + (1-p)*race p (n+1) m
termination_by n m => n+m

variable {p t : ℝ}

theorem edges (p : ℝ) (n : ℕ) :
    race p n 1 = p^n ∧ race p 1 n = 1-(1-p)^n := by
  induction n with
  | zero => simp [race]
  | succ n ih =>
    constructor
    · rw [race,ih.1,race,mul_zero,add_zero,pow_succ']
    rw [race,race,ih.2,pow_succ']
    ring

theorem balance (p : ℝ) (n m : ℕ) :
    race p n (m+1) = p*race p (n-1) (m+1) + (1-p)*race p n m := by
  cases n
  · simp [race]
  rw [race,Nat.succ_sub_one]

theorem recurrence (p : ℝ) (n m : ℕ) :
    race p (n+1) (m+1) = p*race p n (m+1) + (1-p)*race p (n+1) m := by
  rw [race]

theorem mix {a b : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (ab : a ≤ b) :
    a ≤ p*b+(1-p)*a ∧ p*b+(1-p)*a ≤ b := by
  constructor
  · linarith only [mul_nonneg hp (sub_nonneg.mpr ab)]
  linarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr ab)]

theorem mono (hp : 0 ≤ p) (hu : p ≤ 1) (n m : ℕ) :
    race p (n+1) m ≤ race p n m ∧ race p n m ≤ race p n (m+1) := by
  induction n generalizing m with
  | zero =>
    induction m with
    | zero => simp [race]
    | succ m ih =>
      have e := mix hp hu (ih.1.trans ih.2)
      rw [recurrence p 0 m]
      exact ⟨e.2,by simp [race]⟩
  | succ n rec =>
    induction m with
    | zero =>
      have e := rec 0
      refine ⟨by simp [race],?_⟩
      rw [recurrence p n 0]
      exact (mix hp hu (e.1.trans e.2)).1
    | succ m ih =>
      have e := rec (m+1)
      constructor
      · rw [recurrence p (n+1) m]
        exact (mix hp hu (ih.1.trans ih.2)).2
      rw [recurrence p n (m+1)]
      exact (mix hp hu (e.1.trans e.2)).1

theorem right (hp : 0 ≤ p) (hu : p ≤ 1) (n : ℕ) :
    Monotone (race p n) := monotone_nat_of_le_succ fun m => (mono hp hu n m).2

theorem left (hp : 0 ≤ p) (hu : p ≤ 1) (m : ℕ) :
    Antitone (fun n => race p n m) := antitone_nat_of_succ_le fun n => (mono hp hu n m).1

theorem bounds (ht : 1 ≤ t) : 0 ≤ 1/t ∧ 1/t ≤ 1 := by
  have pos := zero_lt_one.trans_le ht
  exact ⟨(one_div_pos.mpr pos).le,(div_le_iff₀ pos).mpr (by rwa [one_mul])⟩

/-- Winning j points is worth at most the same affine function of t^j
for every j, including awards that overshoot the end of the match. -/
theorem affine (ht : 1 ≤ t) (n m j : ℕ) :
    race (1/t) (n-j) (m+1) ≤
      (race (1/t) n (m+1) - race (1/t) n m)*t^j + race (1/t) n m := by
  let p := 1/t
  have tp := zero_lt_one.trans_le ht
  obtain ⟨hp,hu⟩ := bounds ht
  have inv : p*t = 1 := one_div_mul_cancel tp.ne'
  induction j with
  | zero => rw [Nat.sub_zero,pow_zero,mul_one,sub_add_cancel]
  | succ j ih =>
    have r := left hp hu m (Nat.sub_le n j)
    change race p n m ≤ race p (n-j) m at r
    have step := balance p (n-j) m
    have z : race p (n-j-1) (m+1) - race p n m ≤
        (race p (n-j) (m+1) - race p n m) * t := by
      apply le_of_mul_le_mul_left _ (show 0 < p from one_div_pos.mpr tp)
      rw [mul_left_comm,inv,mul_one]
      linarith only [step,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr (show p ≤ 1 from hu))]
    rw [pow_succ,← mul_assoc,← Nat.sub_sub,← sub_le_iff_le_add]
    exact z.trans (mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr ih) tp.le)

#print axioms affine
end DoubleSix.Bernoulli
