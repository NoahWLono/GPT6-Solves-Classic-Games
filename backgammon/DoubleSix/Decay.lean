import DoubleSix.Series

/-! The rate of post-Crawford decay is controlled by a single opening
evaluation with exponential awards, regardless of policy changes. -/
namespace DoubleSix.Series

noncomputable def price (H : Opening) (t : ℝ) := H (fun j => t^j)
def Root (H : Opening) (t : ℝ) := 1 ≤ t ∧ price H t = 1

variable {H : Opening} {P : ℕ → ℝ} {u t : ℝ}

theorem Law.unit (law : Law H) : price H 1 = 1/2 := by
  simpa only [price,one_pow] using law.fair

theorem Law.raise (law : Law H) (ht : 0 ≤ t) (htu : t ≤ u) :
    u * price H t ≤ t * price H u := by
  rw [price,price,← law.scale ht,← law.scale (ht.trans htu)]
  apply law.mono
  rintro (_|j) ⟨lo,_⟩
  · exact False.elim (Nat.not_succ_le_zero _ lo)
  rw [pow_succ',pow_succ' u,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ ht htu _) (ht.trans htu)) ht

theorem Law.ceiling (law : Law H) (ht : 0 ≤ t) (htu : t ≤ u) :
    t^6 * price H u ≤ u^6 * price H t := by
  rw [price,price,← law.scale (pow_nonneg ht _),← law.scale (pow_nonneg (ht.trans htu) _)]
  apply law.mono
  rintro j ⟨_,hi⟩
  have tj : t^6 = t^(6-j)*t^j := by rw [← pow_add,Nat.sub_add_cancel hi]
  have uj : u^6 = u^(6-j)*u^j := by rw [← pow_add,Nat.sub_add_cancel hi]
  rw [tj,uj,mul_assoc,mul_assoc (u^(6-j)),mul_comm (u^j)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht htu _) (mul_nonneg
    (pow_nonneg ht _) (pow_nonneg (ht.trans htu) _))

theorem Law.floor (law : Law H) (ht : 1 ≤ t) : t * (1/2) ≤ price H t := by
  simpa only [law.unit,one_mul] using law.raise zero_le_one ht

theorem Law.range (law : Law H) (h : Root H t) : 2 ≤ t^6 ∧ t ≤ 2 := by
  constructor
  · have g := law.ceiling zero_le_one h.1
    rw [h.2,one_pow,one_mul,law.unit,← mul_div_assoc,mul_one] at g
    simpa only [one_mul] using (le_div_iff₀ zero_lt_two).mp g
  · have g := law.floor h.1
    rw [h.2,← mul_div_assoc,mul_one] at g
    simpa only [one_mul] using (div_le_iff₀ zero_lt_two).mp g

theorem Law.unique (law : Law H) (h : Root H t) (g : Root H u) : t = u := by
  rcases le_total t u with tu|ut
  · have r := law.raise (zero_le_one.trans h.1) tu
    rw [g.2,h.2,mul_one,mul_one] at r
    exact tu.antisymm r
  · have r := law.raise (zero_le_one.trans g.1) ut
    rw [g.2,h.2,mul_one,mul_one] at r
    exact r.antisymm ut

theorem Sequence.geometric (s : Sequence H P) (root : Root H t) (n : ℕ) :
    t^n * P n ≤ 1 ∧ 1 ≤ t^(n+5) * P n := by
  have ht := root.1
  have pos := zero_le_one.trans ht
  have hp : H (fun j => t^j) = 1 := root.2
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n = 0
    · rw [z,s.base,pow_zero,mul_one,mul_one]
      exact ⟨le_rfl,one_le_pow₀ ht⟩
    rw [s.step (Nat.pos_of_ne_zero z),← s.scale (pow_nonneg pos _),
      ← s.scale (pow_nonneg pos _)]
    constructor
    · apply le_trans _ hp.le
      apply s.mono
      rintro j ⟨lo,hi⟩
      rw [window]
      by_cases g : j ≤ n
      · have tn : t^n=t^j*t^(n-j) := by rw [← pow_add,Nat.add_sub_of_le g]
        rw [tn,mul_assoc]
        exact (mul_le_mul_of_nonneg_left (ih (n-j) (by omega)).1 (pow_nonneg pos _)).trans
          (mul_one _).le
      rw [Nat.sub_eq_zero_of_le (by omega : n ≤ j),s.base,mul_one]
      exact pow_le_pow_right₀ ht (by omega)
    · apply le_trans hp.ge
      apply s.mono
      rintro j ⟨lo,hi⟩
      rw [window]
      by_cases g : j ≤ n
      · have tn : t^(n+5)=t^j*t^(n-j+5) := by
          rw [← pow_add,show j+(n-j+5)=n+5 by omega]
        rw [tn,mul_assoc]
        exact (mul_one _).ge.trans
          (mul_le_mul_of_nonneg_left (ih (n-j) (by omega)).2 (pow_nonneg pos _))
      rw [Nat.sub_eq_zero_of_le (by omega : n ≤ j),s.base,mul_one]
      exact pow_le_pow_right₀ ht (by omega)

#print axioms Law.unique
#print axioms Sequence.geometric
end DoubleSix.Series
