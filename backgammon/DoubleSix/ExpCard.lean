import DoubleSix.ExpChance
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-! A table-independent lower bound on every positive win probability
and a sufficient cutoff for testing an exponential price pair. -/
namespace DoubleSix.Exponential
open DoubleSix.Full

theorem minimum {N : ℕ} (count : Fintype.card Spot ≤ N) (s : Spot)
    (live : 0 < probabilityOf s) : 1 ≤ 36^N * probabilityOf s := by
  by_contra! short
  let floor (i : ℕ) := 36^i * probabilityOf s
  have mono : Monotone floor := fun _ _ le =>
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 36) le) live.le
  have hit (i : Fin (N+1)) : ∃ t, probabilityOf t ≤ floor i.val ∧
      ∀ j : ℕ, j < i.val → floor j < probabilityOf t := by
    cases eq : i.val with
    | zero => exact ⟨s,by simp [floor],fun j hj => by omega⟩
    | succ k =>
      have lt := lt_of_le_of_lt (mono (show k+1 ≤ N by omega)) short
      have step : floor (k+1) = 36 * floor k := by unfold floor; rw [pow_succ']; ring
      rw [step] at lt ⊢
      have lo := (show probabilityOf s = floor 0 by simp [floor]).le.trans (mono (Nat.zero_le k))
      obtain ⟨t,lower,upper⟩ := no_gap lt s live lo
      exact ⟨t,upper,fun _ le => (mono (Nat.le_of_lt_succ le)).trans_lt lower⟩
  choose point spec using hit
  have inc : StrictMono (fun i => probabilityOf (point i)) :=
    fun i j le => ((spec i).1).trans_lt ((spec j).2 _ le)
  have inj : Function.Injective point := fun _ _ eq => inc.injective (congrArg probabilityOf eq)
  have imposs := (Fintype.card_le_of_injective _ inj).trans count
  rw [Fintype.card_fin] at imposs
  omega

def boardLimit : ℕ := 2*26^30

theorem count_spots : Fintype.card Spot ≤ boardLimit := by
  have hi := Fintype.card_le_of_injective _ Full.injective
  unfold Spot State boardLimit
  simp only [Fintype.card_prod,Fintype.card_bool,Fintype.card_unit] at *
  simp only [Code,Fintype.card_fun,Fintype.card_fin] at hi
  omega

theorem cutoff {A : ℝ} {h : ℕ} (one : 1 ≤ A) (live : 0 < h)
    (tall : 2*36^boardLimit ≤ A^(2^h:ℕ)) : Big A h := by
  refine ⟨live,one,le_trans (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 2)
    (one_le_pow₀ (by norm_num))) tall,?_⟩
  intro b p
  have low : 1 ≤ 36^boardLimit * chanceA b := minimum count_spots (b,true,()) p
  have le := mul_le_mul_of_nonneg_right tall p.le
  rw [mul_assoc] at le
  exact (le_mul_of_one_le_right (by norm_num) low).trans le

#print axioms minimum
#print axioms count_spots
#print axioms cutoff
end DoubleSix.Exponential
