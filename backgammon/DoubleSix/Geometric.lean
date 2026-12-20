import DoubleSix.Attainment

/-! A common geometric envelope for residual stake and for all exit
contributions, including the full payoff of a triggered fallback. -/
namespace DoubleSix.Flow
open DoubleSix.Plan DoubleSix.Monitor Finset
variable {S : Type}

theorem bounded_mass {A : Mass S} (a : Distribution A) {h : S → ℝ} {M : ℝ}
    (le : ∀ s, h s ≤ M) : A h ≤ M*A unit := by
  induction a with
  | zero => simp
  | point s => simpa [one,unit] using le s
  | plus _ _ l r =>
    simp only [Pi.add_apply,mul_add]
    exact add_le_add l r
  | times q p _ ih =>
    simp only [mul]
    linarith [mul_le_mul_of_nonneg_left ih p]

theorem input {t : S → Plan.Tree S} {A B u v} (a : Step t A u v B) : Distribution A := by
  induction a with
  | zero => exact .zero
  | single => exact .point _
  | plus _ _ l r => exact .plus l r
  | times q p _ ih => exact .times q p ih

def Geometric (policy : S → Plan.Tree S) :=
  ∀ s, ∃ C ρ : ℝ, 0 ≤ C ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ A u v, Play policy s A u v →
    ∀ n : ℕ, A n unit + (u n + v n) ≤ C * ρ^n

variable [Fintype S] {policy : S → Plan.Tree S} {x h : S → ℝ}
theorem geometric (good : Local policy x h) (bd : ∀ s, |x s| ≤ 3) : Geometric policy := by
  classical
  intro s
  let diff (i : S) := h i - risk h (policy i)
  obtain ⟨i,_,low⟩ := exists_min_image univ diff ⟨s,mem_univ _⟩
  obtain ⟨j,_,hi⟩ := exists_max_image univ (fun r => cost (policy r)) ⟨s,mem_univ _⟩
  obtain ⟨k,_,top⟩ := exists_max_image univ h ⟨s,mem_univ _⟩
  let d := diff i
  let M := h k + d
  let ρ := 1 - d/M
  let C := max 0 (cost (policy j))
  have pd : 0 < d := sub_pos.mpr (good.drift i)
  have pm : 0 < M := add_pos (good.pos k) pd
  have pc : 0 ≤ C := le_max_left _ _
  have less : d < M := lt_add_of_pos_left _ (good.pos k)
  have pr : 0 < ρ := sub_pos.mpr ((div_lt_one pm).mpr less)
  have small : ρ < 1 := sub_lt_self _ (div_pos pd pm)
  have upper (r : S) : h r ≤ M := (top r (mem_univ _)).trans (le_add_of_nonneg_right pd.le)
  have gap (r : S) : risk h (policy r) + d ≤ h r := by
    have z : d ≤ h r - risk h (policy r) := low r (mem_univ _)
    linarith
  have ceil (r : S) : cost (policy r) ≤ C := le_max_of_le_right (hi r (mem_univ _))
  have ps := good.pos s
  refine ⟨(1+C)*h s/d,ρ,by positivity,pr,small,?_⟩
  intro A u v play
  have obs (n : ℕ) := bounds policy good bd gap ceil (play.2 n)
  have cap (n : ℕ) : A n h ≤ M * A n unit := bounded_mass (input (play.2 n)) upper
  have dec (n : ℕ) : A (n+1) h ≤ A n h * ρ := by
    have change : A n h * (d/M) ≤ d * A n unit := by
      rw [← mul_div_assoc,div_le_iff₀ pm]
      linarith [mul_le_mul_of_nonneg_left (cap n) pd.le]
    unfold ρ
    rw [mul_sub,mul_one,le_sub_iff_add_le]
    exact (add_le_add le_rfl change).trans (obs n).drift
  have geom (n : ℕ) : A n h ≤ h s * ρ^n := by
    induction n with
    | zero => simp [play.1,one]
    | succ n ih =>
      rw [pow_succ,← mul_assoc]
      exact (dec n).trans (mul_le_mul_of_nonneg_right ih pr.le)
  intro n
  have weight : d * A n unit ≤ h s * ρ^n :=
    (le_add_of_nonneg_left (obs (n+1)).nonneg).trans ((obs n).drift.trans (geom n))
  have debt : A n unit + (u n + v n) ≤ (1+C) * A n unit := by linarith [(obs n).exits]
  apply debt.trans
  rw [div_mul_eq_mul_div,le_div_iff₀ pd]
  linarith [mul_le_mul_of_nonneg_left weight (show 0 ≤ 1+C by positivity)]

#print axioms geometric
end DoubleSix.Flow

namespace DoubleSix.Attainment
open DoubleSix.Extremal
theorem uniform (j : Bool) (size : Enumerate.Fifteen) (player : Bool) :
    Flow.Geometric (strategy j size player) := by
  have good := (Search.check _ _ (covers size) _).mp (passes j size player)
  exact Flow.geometric (Monitor.policy_correct _ (money_positive j player) _ good)
    (bounded j size player)
#print axioms uniform
end DoubleSix.Attainment
