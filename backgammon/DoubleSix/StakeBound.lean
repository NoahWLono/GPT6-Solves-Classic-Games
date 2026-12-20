import DoubleSix.StakeRate
import DoubleSix.StakeDigits

/-! Moving from a finite plan to all scores. The exponent m-1 reserves
the final point for the Crawford boundary. -/
namespace DoubleSix.Stakes

abbrev Scores := ℕ → ℕ → ℝ

structure Principle (f : Scores) : Prop where
  over : ∀ n : ℕ, 0 < n → f n 0 ≤ 0
  bound : ∀ n m : ℕ, f n m ≤ 1
  crawford : ∀ n : ℕ, 0 < n → f n 1 ≤ (1/2)^((n+5)/6)
  game : ∀ n m : ℕ, 1 < n → 1 < m → ∀ h : ℝ,
    Plan (fun j => f (n-j) m) (fun j => f n (m-j)) 1 1 1 (2*h) → f n m ≤ h

structure CurvePair (a b : ℝ) : Prop where
  up : 1 < a
  pos : 0 < b
  low : b ≤ 1
  six : a^6 ≤ 2
  plan : Plan (fun j => a^j) (fun j => b^j) 1 1 1 2

variable {f : Scores} {a b : ℝ} {U V A B : ℕ}

theorem CurvePair.order (h : CurvePair a b) : a*b ≤ 1 := by
  have r := (h.plan.here.points 1 le_rfl (by decide)).1
  norm_num at r
  linarith only [mul_le_mul_of_nonneg_left r (zero_lt_one.trans h.up).le,sq_nonneg (a-1)]

theorem CurvePair.short (h : CurvePair a b) (n : ℕ) :
    (1/2:ℝ)^((n+5)/6)*a^n ≤ 1 := by
  let j := (n+5)/6
  have c : a^n ≤ 2^j :=
    (pow_le_pow_right₀ h.up.le (by unfold j; omega : n ≤ 6*j)).trans (by
      rw [pow_mul]; exact pow_le_pow_left₀ (pow_nonneg (zero_lt_one.trans h.up).le _) h.six _)
  rw [one_div_pow,div_mul_eq_mul_div,one_mul,div_le_iff₀ (pow_pos (by norm_num) _),one_mul]
  exact c

theorem CurvePair.price (h : CurvePair a b) (g : Principle f) (n m : ℕ) :
    f n m * (a^n*b^(m-1)) ≤ 1 := by
  have p := zero_lt_one.trans h.up
  have pay (i j : ℕ) : 0 < a^i*b^(j-1) :=
    mul_pos (pow_pos p _) (pow_pos h.pos _)
  have easy (i j) (e : a^i*b^(j-1) ≤ 1) : f i j*(a^i*b^(j-1)) ≤ 1 := by
    simpa only [one_mul] using (mul_le_mul_of_nonneg_right (g.bound i j) (pay i j).le).trans
      (show 1*(a^i*b^(j-1)) ≤ 1 by rwa [one_mul])
  suffices solve : ∀ z i j : ℕ, i+j < z → f i j*(a^i*b^(j-1)) ≤ 1 from
    solve (n+m+1) n m (by omega)
  intro z
  induction z with
  | zero => intro i j q; omega
  | succ z rec =>
    intro i j len
    by_cases first : i=0
    · apply easy
      rw [first,pow_zero,one_mul]
      exact pow_le_one₀ h.pos.le h.low
    by_cases endgame : j=0
    · subst j
      exact (mul_nonpos_of_nonpos_of_nonneg (g.over i (by omega)) (pay i 0).le).trans
        zero_le_one
    by_cases c : j=1
    · subst j
      rw [Nat.sub_self,pow_zero,mul_one]
      exact (mul_le_mul_of_nonneg_right (g.crawford _ (by omega)) (pow_pos p i).le).trans
        (h.short i)
    by_cases a1 : i=1
    · subst i
      apply easy
      rw [pow_one]
      exact (mul_le_mul_of_nonneg_left (show b^(j-1) ≤ b by
        simpa using pow_le_pow_of_le_one h.pos.le h.low (show 1 ≤ j-1 by omega)) p.le).trans h.order
    let D := a^i*b^(j-1)
    have dp : 0 < D := pay i j
    rw [← le_div_iff₀ dp]
    apply g.game i j (by omega) (by omega)
    refine h.plan.scale Nat.one_pos (one_div_pos.mpr dp).le ?_ ?_ (mul_comm _ _).le
    · intro k hk
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ dp]
      by_cases q : k ≤ i
      · have r := mul_le_mul_of_nonneg_right (rec (i-k) j (by omega)) (pow_pos p k).le
        rw [one_mul,mul_assoc,mul_right_comm (a^(i-k)),← pow_add,Nat.sub_add_cancel q] at r
        exact r
      refine le_trans (mul_le_mul_of_nonneg_right (g.bound _ _) dp.le) ?_
      rw [one_mul]
      exact (mul_le_of_le_one_right (pow_pos p i).le (pow_le_one₀ h.pos.le h.low)).trans
        (pow_le_pow_right₀ h.up.le (by omega))
    intro k hk
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ dp]
    by_cases q : k < j
    · have r := mul_le_mul_of_nonneg_right (rec i (j-k) (by omega)) (pow_pos h.pos k).le
      rw [one_mul,mul_assoc,mul_assoc,← pow_add,show j-k-1+k=j-1 by omega] at r
      exact r
    rw [show j-k=0 by omega]
    exact (mul_nonpos_of_nonpos_of_nonneg (g.over i (by omega)) dp.le).trans
      (pow_pos h.pos k).le

theorem Digits.Result.pair (h : Digits.Result A B) :
    CurvePair (((A:ℝ)+1)/A) ((B:ℝ)/(B+1)) :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1,h.2.2.2.2⟩

variable {q : ℝ}

theorem GeometricPlan.pair (h : GeometricPlan U V q) (v : 0 < V) :
    CurvePair (q^V) (1/q^U) := by
  have p := zero_lt_one.trans h.1
  have g : 1 ≤ q^U := one_le_pow₀ h.1.le
  refine ⟨one_lt_pow₀ h.1 v.ne', one_div_pos.mpr (pow_pos p _),
    (div_le_iff₀ (pow_pos p _)).mpr (by rwa [one_mul]),?_,?_⟩
  · rw [← pow_mul]
    exact h.2.1
  have a : (fun j : ℕ => (q^V)^j) = (fun j : ℕ => q^(V*j)) :=
    funext fun j => (pow_mul _ _ _).symm
  have b : (fun j : ℕ => (1/q^U)^j) = (fun j : ℕ => 1/q^(U*j)) := by
    funext j
    rw [one_div_pow,pow_mul]
  rw [a,b]
  exact h.2.2

theorem GeometricPlan.gap (h : GeometricPlan U V q) (hv : 0 < V)
    (g : Principle f) (n m : ℕ) :
    f n m * q^(V*n) ≤ q^(U*(m-1)) := by
  have take := (h.pair hv).price g n m
  rw [one_div_pow,← pow_mul,← pow_mul,mul_one_div,← mul_div_assoc,
    div_le_iff₀ (pow_pos (zero_lt_one.trans h.1) _),one_mul] at take
  exact take

theorem Principle.exponent (g : Principle f) (hv : 0 < V) (h : (1:ℝ) < U/(V:ℝ))
    (root : 1 < ((U:ℝ)/V - 1/2)*((U:ℝ)/V)) :
    ∃ q : ℝ, 1 < q ∧ ∀ n m, f n m * q^(V*n) ≤ q^(U*(m-1)) := by
  obtain ⟨q,hq⟩ := possibility hv h root
  exact ⟨q,hq.1,hq.gap hv g⟩

#print axioms CurvePair.price
#print axioms Principle.exponent
end DoubleSix.Stakes
