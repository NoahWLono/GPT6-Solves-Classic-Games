import DoubleSix.ChanceMirror
import DoubleSix.RateAccuracy

/-! Count only distinct win chances *below* one half. Forgetting checker
order and permanent names tightens the global height without a value table. -/
namespace DoubleSix.Exponential
open DoubleSix.Full Real

theorem minimum_physical (s : Spot)
    (live : 0 < probabilityOf s) : 1 ≤ 36^(placements+1) * probabilityOf s := by
  by_contra! short
  let N := placements
  let floor (i : ℕ) := 36^i * probabilityOf s
  have last : floor N < 1/2 := by
    rw [pow_succ',mul_assoc] at short
    change 36 * floor N < 1 at short
    linarith only [short]
  have high : floor N < 1 := last.trans (by norm_num)
  have mono : Monotone floor := fun _ _ le =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 36) le) live.le
  have hit (i : Fin (N+1)) : ∃ t, probabilityOf t ≤ floor i.val ∧
      ∀ j : ℕ, j < i.val → floor j < probabilityOf t := by
    cases eq : i.val with
    | zero => exact ⟨s,by simp [floor],fun j hj => by omega⟩
    | succ k =>
      have lt := lt_of_le_of_lt (mono (show k+1 ≤ N by omega)) high
      have step : floor (k+1) = 36 * floor k := by unfold floor; rw [pow_succ']; ring
      rw [step] at lt ⊢
      have lo := (show probabilityOf s = floor 0 by simp [floor]).le.trans (mono (Nat.zero_le k))
      obtain ⟨t,lower,upper⟩ := no_gap lt s live lo
      exact ⟨t,upper,fun _ le => (mono (Nat.le_of_lt_succ le)).trans_lt lower⟩
  choose point spec using hit
  have inc : StrictMono (fun i => probabilityOf (point i)) :=
    fun i j le => ((spec i).1).trans_lt ((spec j).2 _ le)
  have small (i : Fin (N+1)) := (spec i).1.trans_lt
    ((mono (show i.val ≤ N by omega)).trans_lt last)
  have inj : Function.Injective (fun i => physical (point i)) :=
    fun i j h => inc.injective (no_collision (small i) (small j) h)
  have imposs := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_fin] at imposs
  exact (Nat.not_succ_le_self placements) imposs

theorem cutoff_physical {A : ℝ} {h : ℕ} (one : 1 ≤ A) (live : 0 < h)
    (tall : 2*36^(placements+1) ≤ A^(2^h:ℕ)) : Big A h := by
  refine ⟨live,one,le_trans (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2)
    (one_le_pow₀ (by norm_num))) tall,?_⟩
  intro b p
  have low : 1 ≤ 36^(placements+1) * chanceA b := minimum_physical (b,true,()) p
  have le := mul_le_mul_of_nonneg_right tall p.le
  rw [mul_assoc] at le
  exact (le_mul_of_one_le_right (by norm_num) low).trans le

theorem tall_one : Big (exp 1) 66 := by
  have two : 2 ≤ exp 1 := by linarith only [add_one_le_exp 1]
  have thirty : 36 ≤ exp (15/4) := by
    have up := pow_le_pow_left₀ (by norm_num) (add_one_le_exp (15/4/64)) 64
    rw [← Real.exp_nat_mul] at up
    norm_num at up
    exact (le_trans (by norm_num) up)
  apply cutoff_physical (by linarith only [two]) (by decide)
  refine le_trans (mul_le_mul two (pow_le_pow_left₀ (by norm_num) thirty (placements+1))
      (by positivity) (by positivity)) ?_
  rw [← Real.exp_nat_mul,← Real.exp_add,← Real.exp_nat_mul, Real.exp_le_exp]
  norm_num [placements]

#print axioms minimum_physical
#print axioms cutoff_physical
#print axioms tall_one
end DoubleSix.Exponential

namespace DoubleSix.MatchRate
open DoubleSix.Exponential

def compact (k : ℕ) := (k*(6*(placements+1)+1)).log2+1

theorem gridSmall {k : ℕ} (kp : 0 < k) : Mesh (baseQ k) k (k*k) (compact k) := by
  obtain ⟨one,win,loss⟩ := meshParameters kp
  exact ⟨one,win,loss,cutoff_physical one.le (Nat.succ_pos _)
    (reach_size one.le win Nat.lt_log2_self.le)⟩

#print axioms gridSmall
end DoubleSix.MatchRate
