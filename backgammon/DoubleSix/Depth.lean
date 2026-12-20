import DoubleSix.Initial

namespace DoubleSix.Executable
open DoubleSix.Arena DoubleSix.Rules DoubleSix.Full

/-- A closed-form sufficient depth. This is an existence and computability
bound. No full 1260-turn tree is expanded by the verification tests. -/
def blocks (span : ℕ) (bits : ℕ) := span * 2^bits * 36^1260
def depth (span bits : ℕ) := 1260 * blocks span bits

theorem geometric_linear (r : ℝ) (lo : 0 ≤ r) (n : ℕ) :
    r^n * (1 + n * (1-r)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,Nat.cast_succ]
    have h := mul_nonneg (mul_nonneg (pow_nonneg lo n)
      (show (0:ℝ) ≤ (n : ℝ)+1 by positivity)) (sq_nonneg (1-r))
    linarith only [ih,h]

theorem depth_bound (span bits : ℕ) :
    (span:ℝ) * rho^(blocks span bits) ≤ 1 / 2^bits := by
  let n := blocks span bits
  have z := geometric_linear rho rho_range.1 n
  have prod : (n:ℝ) * (1-rho) = span * (2:ℝ)^bits := by
    dsimp only [n,blocks,rho]
    simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    rw [sub_sub_cancel,one_div,inv_pow,mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num : (36:ℝ) ≠ 0)),mul_one]
  rw [prod] at z
  apply (le_div_iff₀ (by positivity : (0:ℝ) < 2^bits)).mpr
  have h : 0 ≤ rho^n := pow_nonneg rho_range.1 _
  change span * rho^n * _ ≤ _
  linarith only [z,h]

variable {C : Type} [Fintype C] (rewards : Rewards C)

theorem precision {l u : ℚ} (b : Bounded rewards l u) (h : l ≤ u)
    {span : ℕ} (range : u-l ≤ span) (bits : ℕ) :
    Bracket _ (game (terms rewards))
      (embed (evaluate rewards (depth span bits) l))
      (embed (evaluate rewards (depth span bits) u)) (1 / 2^bits) := by
  rw [exact_iterate,exact_iterate]
  obtain ⟨lo,hi⟩ := initial_pair rewards b h
  obtain ⟨left,right,width⟩ := block_certificate _ _ lo hi (blocks span bits)
  have d : dist (fun _ : State C => (u:ℝ)) (fun _ => (l:ℝ)) ≤ span := by
    apply (dist_pi_le_iff (by positivity : (0:ℝ) ≤ span)).mpr
    intro s
    have le : (l:ℝ) ≤ u := by exact_mod_cast h
    rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr le)]
    exact_mod_cast range
  exact ⟨left,right,fun s => (width s).trans ((mul_le_mul_of_nonneg_right d
    (pow_nonneg rho_range.1 _)).trans (depth_bound _ _))⟩

def lowerCash (k bits : ℕ) (j : Bool) :=
  evaluate (cash k j) (depth (6*2^k) bits) (-(3*2^k))
def upperCash (k bits : ℕ) (j : Bool) :=
  evaluate (cash k j) (depth (6*2^k) bits) (3*2^k)

/-- Every pre-roll 15-man state, any cap 2^k, with or without Jacoby.
The orientation here is fixed-player payoff, in points. -/
theorem capped (k bits : ℕ) (j : Bool) :
    Bracket _ (game (money k j)) (embed (lowerCash k bits j)) (embed (upperCash k bits j))
      (1 / 2^bits) := by
  rw [← cash_terms]
  have h : (0:ℚ) ≤ 3 * 2^k := by positivity
  exact precision _ (cash_bound k j) (by linarith) (span:=6*2^k) (by push_cast; linarith) bits

#print axioms capped
end DoubleSix.Executable
