import DoubleSix.StakeClimb

/-! Linear envelopes on a finite interval for powers of (M+1)/M
and its reciprocal. No logarithms or floating-point operations. -/
namespace DoubleSix.Stakes

variable {M q : ℝ}

theorem stretch (h : 0 < M) (u : q*M = M+1) (n : ℕ) :
    M+n ≤ q^n*M ∧ q^n*(M-n) ≤ M := by
  have pos : 1 ≤ q := (le_of_mul_le_mul_right (by rw [u,one_mul]; linarith) h)
  have nonneg := zero_le_one.trans pos
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have inc : 1 ≤ q^n := one_le_pow₀ pos
    constructor
    · rw [mul_assoc,u,mul_add,mul_one]
      linarith only [ih.1,inc]
    have local_step : q*(M-(n+1:ℝ)) ≤ M-n := by
      rw [mul_sub,u]
      have right := le_mul_of_one_le_left (show (0:ℝ) ≤ n+1 by
        exact add_nonneg (Nat.cast_nonneg _) zero_le_one) pos
      linarith only [right]
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left local_step (pow_nonneg nonneg _)).trans ih.2

theorem power_upper (h : 0 < M) (u : q*M = M+1) (n : ℕ) (t : ℝ)
    (low : (n:ℝ) ≤ t) (high : t < M) :
    q^n ≤ 1 + (n:ℝ)/(M-t) := by
  have a := sub_pos.mpr high
  have b := sub_pos.mpr (lt_of_le_of_lt low high)
  refine le_trans ?_ (add_le_add_left
    (div_le_div_of_nonneg_left (Nat.cast_nonneg n) a (sub_le_sub_left low M)) (1:ℝ))
  rw [one_add_div b.ne',sub_add_cancel,le_div_iff₀ b]
  exact (stretch h u n).2

theorem power_lower (h : 0 < M) (u : q*M = M+1) (n : ℕ) (t : ℝ)
    (low : (n:ℝ) ≤ t) :
    1/q^n ≤ 1 - (n:ℝ)/(M+t) := by
  have hq : 0 < q := pos_of_mul_pos_left (show 0 < q*M by rw [u]; linarith) h.le
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg _
  have a := add_pos_of_pos_of_nonneg h hn
  refine le_trans ?_ (sub_le_sub_left
    (div_le_div_of_nonneg_left hn a (add_le_add_left low M)) (1:ℝ))
  have split : 1-(n:ℝ)/(M+n) = M/(M+n) := by
    rw [← div_self a.ne',← sub_div,add_sub_cancel_right]
  rw [split,div_le_div_iff₀ (pow_pos hq _) a,one_mul,mul_comm M]
  exact (stretch h u n).1

variable {V U N : ℕ} {r : ℝ}

theorem exponential (h : 0 < M) (u : q*M = M+1)
    (size : 5*(V:ℝ)*N ≤ M)
    (room : r*V*(M+U*N) ≤ (U:ℝ)*(M-V*N)) :
    Slope N (fun j => q^(V*j)) (fun j => 1/q^(U*j)) (V/(M-V*N)) r := by
  have a : (V:ℝ)*N < M := by linarith only [h,size]
  have b := sub_pos.mpr a
  have c := add_pos_of_pos_of_nonneg h (mul_nonneg (Nat.cast_nonneg U) (Nat.cast_nonneg N))
  have nonneg : 0 ≤ q := le_of_mul_le_mul_right (by rw [zero_mul,u]; linarith) h
  constructor
  · exact div_nonneg (Nat.cast_nonneg _) b.le
  · rw [div_mul_eq_mul_div,div_le_iff₀ b]
    linarith only [size]
  · intro j _ le
    refine ⟨pow_nonneg nonneg _,?_⟩
    rw [div_mul_eq_mul_div,← Nat.cast_mul]
    apply power_upper h u _ _ _ a
    exact_mod_cast Nat.mul_le_mul_left V le
  intro j _ le
  refine ⟨div_nonneg zero_le_one (pow_nonneg nonneg _),?_⟩
  have e : ((U*j:ℕ):ℝ) ≤ (U:ℝ)*N := by exact_mod_cast Nat.mul_le_mul_left U le
  refine (power_lower h u (U*j) _ e).trans (sub_le_sub_left ?_ _)
  rw [Nat.cast_mul,← mul_assoc,← div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  rw [← mul_div_assoc,div_le_div_iff₀ b c]
  exact room

#print axioms exponential
end DoubleSix.Stakes
