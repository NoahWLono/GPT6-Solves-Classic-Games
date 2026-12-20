import Mathlib.Data.Real.Basic

/-! Six-award recursion after Crawford. Natural subtraction saturates at zero.
The opening operator sees possible trailer wins worth one through six
points. There is no assumption of independence of successive game scores
and no assumption that the optimal policies eventually stabilize. -/

namespace DoubleSix.Series

abbrev Reward := ℕ → ℝ
abbrev Opening := Reward → ℝ
noncomputable def window (P : ℕ → ℝ) (n : ℕ) : Reward := fun j => P (n-j)
def Award (j : ℕ) : Prop := 1 ≤ j ∧ j ≤ 6

structure Law (H : Opening) : Prop where
  mono : ∀ {v w : Reward}, (∀ j, Award j → v j ≤ w j) → H v ≤ H w
  scale : ∀ {a : ℝ}, 0 ≤ a → ∀ v, H (fun j => a * v j) = a * H v
  fair : H (fun _ => 1) = 1/2

structure Sequence (H : Opening) (P : ℕ → ℝ) : Prop extends Law H where
  base : P 0 = 1
  step : ∀ {n : ℕ}, 0 < n → P n = H (window P n)

variable {H : Opening} {P : ℕ → ℝ}

theorem Law.constant (law : Law H) {a : ℝ} (ha : 0 ≤ a) :
    H (fun _ => a) = a * (1/2) := by
  simpa only [mul_one, law.fair] using law.scale ha (fun _ => 1)

theorem Sequence.first (s : Sequence H P) : P 1 = 1/2 := by
  have e (j) (h : Award j) : window P 1 j = 1 := by
    rw [window,Nat.sub_eq_zero_of_le h.1,s.base]
  rw [s.step Nat.one_pos,← s.fair]
  exact le_antisymm (s.mono fun j h => (e j h).le) (s.mono fun j h => (e j h).ge)

theorem Sequence.down (s : Sequence H P) (n : ℕ) : P (n+1) ≤ P n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · rw [z,s.first,s.base]
      exact div_le_self zero_le_one one_le_two
    rw [s.step (Nat.succ_pos n),s.step (Nat.pos_of_ne_zero z)]
    apply s.mono
    rintro j ⟨lo,hi⟩
    simp only [window]
    by_cases g : n < j
    · rw [Nat.sub_eq_zero_of_le (by omega : n+1 ≤ j),Nat.sub_eq_zero_of_le g.le]
    rw [show n+1-j = n-j+1 by omega]
    exact ih _ (by omega)

theorem Sequence.decreases (s : Sequence H P) {m n : ℕ} (h : m ≤ n) : P n ≤ P m := by
  induction n, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact (s.down n).trans ih

theorem Sequence.half (s : Sequence H P) (n : ℕ) (h : 0 ≤ P n) :
    P n * (1/2) ≤ P (n+1) := by
  rw [← s.constant h,s.step (Nat.succ_pos _)]
  apply s.mono
  rintro j ⟨l,_⟩
  exact s.decreases (show n+1-j ≤ n by omega)

theorem Sequence.positive (s : Sequence H P) (n : ℕ) : 0 < P n := by
  induction n with
  | zero => rw [s.base]; exact zero_lt_one
  | succ n ih => exact lt_of_lt_of_le (mul_pos ih (half_pos zero_lt_one)) (s.half n ih.le)

theorem Sequence.product_lower (s : Sequence H P) (n m : ℕ) : P n * P m ≤ P (n+m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases z : m = 0
    · rw [z,s.base,mul_one,Nat.add_zero]
    rw [s.step (Nat.pos_of_ne_zero z),s.step (show 0 < n+m by omega),
      ← s.scale (s.positive n).le]
    apply s.mono
    rintro j ⟨lo,hi⟩
    simp only [window]
    by_cases g : j ≤ m
    · rw [Nat.add_sub_assoc g]
      exact ih _ (by omega)
    rw [Nat.sub_eq_zero_of_le (by omega : m ≤ j),s.base,mul_one]
    exact s.decreases (by omega)

theorem Sequence.product_upper (s : Sequence H P) (n m : ℕ) :
    P (n+m+5) ≤ P n * P m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases z : m = 0
    · rw [z,s.base,mul_one]
      exact s.decreases (by omega)
    rw [s.step (show 0 < n+m+5 by omega),s.step (Nat.pos_of_ne_zero z),
      ← s.scale (s.positive n).le]
    apply s.mono
    rintro j ⟨lo,hi⟩
    simp only [window]
    by_cases g : j ≤ m
    · rw [show n+m+5-j=n+(m-j)+5 by omega]
      exact ih _ (by omega)
    rw [Nat.sub_eq_zero_of_le (by omega : m ≤ j),s.base,mul_one]
    exact s.decreases (by omega)

def Band (P : ℕ → ℝ) (a b : ℝ) (n : ℕ) : Prop :=
  a * P n ≤ P (n-1) ∧ P (n-1) ≤ b * P n

theorem Sequence.band (s : Sequence H P) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {N : ℕ} (hN : 0 < N) (seed : ∀ i, N ≤ i → i < N+6 → Band P a b i) :
    ∀ i, N ≤ i → Band P a b i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases endSeed : i < N+6
    · exact seed i hi endSeed
    have prev (j) (h : Award j) := ih (i-j) (by unfold Award at h; omega)
      (by unfold Award at h; omega)
    rw [Band,s.step (by omega : 0 < i),s.step (by omega : 0 < i-1),
      ← s.scale ha,← s.scale hb]
    constructor
    · apply s.mono
      intro j hj
      rw [window,window,show i-1-j=i-j-1 by omega]
      exact (prev j hj).1
    · apply s.mono
      intro j hj
      rw [window,window,show i-1-j=i-j-1 by omega]
      exact (prev j hj).2

#print axioms Sequence.product_upper
#print axioms Sequence.band
end DoubleSix.Series
