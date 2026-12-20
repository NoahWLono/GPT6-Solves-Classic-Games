import DoubleSix.TiltDiagonal

/-! A necessary inequality for any pair of geometric bases, even
allowing a constant prefactor and testing just sufficient caps. -/
namespace DoubleSix.Tilt
open DoubleSix.Contest Finset

variable {A L C t q : ℝ} {U V : ℕ}

def Ceiling (A L C : ℝ) : Prop :=
  ∀ n m : ℕ, F (n+m+1) n (m+1) * A^n * L^m ≤ C

theorem Ceiling.total (h : Ceiling A L C) (pa : 0 ≤ A) (pl : 0 ≤ L) (s : ℕ) :
    row (weighted critical A L) s ≤ 14*C*(s+1)^2 := by
  have step (n : ℕ) (hn : n ∈ range (s+1)) :
      weighted critical A L n (s-n) ≤ 14*(↑(s+1):ℝ)*C := by
    let m := s-n
    have eq : n+m=s := Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hn))
    have b := h n m
    rw [eq] at b
    have e := at_critical (Nat.succ_pos s) (Nat.lt_two_pow_self.le)
      (show n ≤ s+1 by omega) (show m+1 ≤ s+1 by omega)
    have t := mul_le_mul_of_nonneg_right e (mul_nonneg (pow_nonneg pa n) (pow_nonneg pl m))
    have g := mul_le_mul_of_nonneg_left b (show 0 ≤ 14*(↑(s+1):ℝ) by positivity)
    change bank critical n (m+1)*A^n*L^m ≤ _
    linarith only [t,g]
  refine (sum_le_sum step).trans ?_
  rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_succ]
  exact le_of_eq (by ring)

theorem slow (c : 0 ≤ C) (h : ∀ s : ℕ, t^s ≤ 14*C*(s+1)^2) : t ≤ 1 := by
  by_contra! one
  have pos := sub_pos.mpr one
  obtain ⟨n,hi⟩ := exists_nat_gt (224*C/(t-1)^3)
  have huge := (div_lt_iff₀ (pow_pos pos 3)).mp hi
  have np : 0 < n := Nat.cast_pos.mp ((div_nonneg (by positivity) (by positivity)).trans_lt hi)
  have ns : (1:ℝ) ≤ n := by exact_mod_cast np
  have above : (n:ℝ)*(t-1) ≤ t^n := by
    have x := one_add_mul_le_pow (show -2 ≤ t-1 by linarith) n
    rw [add_sub_cancel] at x
    linarith only [x]
  have y := pow_le_pow_left₀ (by positivity) above 3
  have w := h (n*3)
  rw [pow_mul,Nat.cast_mul,Nat.cast_ofNat] at w
  have a : ((n:ℝ)*3+1)^2 ≤ (4*n)^2 := pow_le_pow_left₀ (by positivity) (by linarith) _
  linarith only [y,w,mul_le_mul_of_nonneg_left a (show 0 ≤ 14*C by positivity),
    mul_lt_mul_of_pos_left huge (show 0 < (n:ℝ)^2 by positivity)]

theorem Ceiling.necessary (h : Ceiling A L C) (pa : 0 ≤ A) (pl : 0 ≤ L) (c : 0 ≤ C) :
    critical*(A-1) ≤ 1-L := by
  have h' := slow c fun s => (lower_sum start pa pl s).trans (h.total pa pl s)
  have t := (div_le_iff₀ (show 0 < critical+1 by linarith only [start])).mp h'
  linarith only [t]

theorem as_ceiling (one : 1 < q)
    (h : ∀ k : ℕ, 0 < k → ∀ n m, F k n m * q^(V*n) ≤ q^(U*(m-1))) :
    Ceiling (q^V) (1/q^U) 1 := by
  intro n m
  have g := h _ (Nat.succ_pos (n+m)) n (m+1)
  rw [Nat.add_sub_cancel_right,pow_mul,pow_mul] at g
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,div_le_iff₀
    (pow_pos (pow_pos (zero_lt_one.trans one) U) m),one_mul]
  exact g

theorem necessary_power (one : 1 < q)
    (constraint : critical*(q^V-1) ≤ 1-1/q^U) :
    critical*q*V ≤ U := by
  have p := zero_lt_one.trans one
  have inv := one_div_pos.mpr p
  have up := one_add_mul_le_pow (show -2 ≤ 1/q-1 by linarith only [inv]) U
  have low := one_add_mul_le_pow (show -2 ≤ q-1 by linarith only [one]) V
  rw [add_sub_cancel,div_pow,one_pow] at up
  rw [add_sub_cancel] at low
  have b := (mul_le_mul_of_nonneg_left (show (V:ℝ)*(q-1) ≤ q^V-1 by linarith only [low])
    (zero_le_one.trans start)).trans constraint
  have c := mul_le_mul_of_nonneg_left
    (show critical*((V:ℝ)*(q-1)) ≤ U*(1-1/q) by linarith only [b,up]) p.le
  apply le_of_mul_le_mul_right _ (sub_pos.mpr one)
  linarith only [c,congrArg ((U:ℝ)*·) (mul_one_div_cancel p.ne')]

theorem rate_iff (hv : 0 < V) : Rates U V ↔ critical < U/(V:ℝ) := by
  refine ⟨?_,phase hv⟩
  rintro ⟨q,one,h⟩
  have p := zero_lt_one.trans one
  have step := (as_ceiling one h).necessary (pow_nonneg p.le _)
    (one_div_pos.mpr (pow_pos p U)).le zero_le_one
  have g := necessary_power one step
  exact lt_of_lt_of_le (lt_mul_of_one_lt_right (zero_lt_one.trans_le start) one)
    ((le_div_iff₀ (Nat.cast_pos.mpr hv)).mpr g)

#print axioms Ceiling.necessary
#print axioms rate_iff
end DoubleSix.Tilt
