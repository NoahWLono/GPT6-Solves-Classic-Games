import DoubleSix.LastFlow
import DoubleSix.LastLegal
import DoubleSix.Stochastic

/-! The reserved exits after n continuing rolls have probability
count(n,s)/36^(n+1) and pay 2^(n+1) in absolute value. Their signs
alternate. This file proves the two positive numerical series unbounded. -/
namespace DoubleSix.Last
open DoubleSix.Rules
open Finset

theorem positive_transition {n s b} {r : Pair} (shape : Perm (board n s) b) (h : 0 < weight s)
    (dice : 1 ≤ r.1 ∧ r.1 ≤ 6 ∧ 1 ≤ r.2 ∧ r.2 ≤ 6) (next : 0 < weight (selected s r)) :
    ∃ tr z, (tr,z) ∈ moves b r.1 r.2 ∧ Perm (board n (selected s r)) z.swap := by
  obtain ⟨tr,ok⟩ := policy n h dice next
  obtain ⟨z,legal,e⟩ := change_turn shape ok
  exact ⟨tr,z,legal,e.swap⟩

theorem signalled_exit {n s b} (shape : Perm (board n s) b) (h : 0 < weight s) :
    ∃ tr z, (tr,z) ∈ moves b 1 1 ∧ (∃ p ∈ z.1, 0 < p) ∧ ∃ q ∈ z.2, 0 < q := by
  obtain ⟨tr,u,ok,⟨p,hp,pp⟩,⟨q,hq,pq⟩⟩ := reserve n h
  obtain ⟨z,legal,e⟩ := change_turn shape ok
  exact ⟨tr,z,legal,⟨p,e.1.mem_iff.mp hp,pp⟩,q,e.2.mem_iff.mp hq,pq⟩

theorem opening_seed : Perm (board 14 (25,6)) target ∧ 0 < weight (25,6) := by
  exact ⟨reorder.symm,by rw [seeds.1];decide⟩

noncomputable def amount (s : Pair) (n : ℕ) :=
  (count n s : ℝ) * 2^(n+1) / 36^(n+1)

theorem floor_amount (s : Pair) (n : ℕ) :
    (weight s : ℝ) / 90 ≤ amount s n := by
  have bound : (18:ℝ)^n * weight s ≤ 5 * (count n s : ℝ) := by exact_mod_cast growth n s
  unfold amount
  rw [show (36:ℝ)=(2*18:ℝ) by norm_num,mul_pow]
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 90) (by positivity)]
  rw [pow_succ (18:ℝ)]
  have h := mul_le_mul_of_nonneg_left bound (show (0:ℝ) ≤ 18*2^(n+1) by positivity)
  linarith

theorem both_signs {s : Pair} (hs : 0 < weight s) (parity : Nat) (M : ℝ) :
    ∃ N : Nat, M < ∑ i ∈ range N, amount s (2*i+parity) := by
  have c : 0 < (weight s:ℝ)/90 := by positivity
  obtain ⟨N,h⟩ := exists_nat_gt (M / ((weight s:ℝ)/90))
  refine ⟨N,((div_lt_iff₀ c).mp h).trans_le ?_⟩
  have d := sum_le_sum (s:=range N) (fun i _ => floor_amount s (2*i+parity))
  simpa using d

#print axioms both_signs
end DoubleSix.Last
