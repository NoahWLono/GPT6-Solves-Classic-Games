import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter Function Topology
namespace DoubleSix.Stochastic

/-- The step hypothesis is conditional survival, already integrated over
histories at each block boundary. No independence between blocks is needed. -/
theorem geometric_stop {δ : ℝ} (pos : 0 < δ) (cap : δ ≤ 1)
    (tail : ℕ → ℝ) (zero : tail 0 ≤ 1) (nonneg : ∀ k, 0 ≤ tail k)
    (step : ∀ k, tail (k+1) ≤ (1-δ)*tail k) :
    (∀ k, tail k ≤ (1-δ)^k) ∧ Tendsto tail atTop (𝓝 0) := by
  have h : ∀ k, tail k ≤ (1-δ)^k := by
    intro k
    induction k with
    | zero => simpa using zero
    | succ n ih =>
      rw [pow_succ']
      exact (step n).trans (mul_le_mul_of_nonneg_left ih (by linarith))
  exact ⟨h,tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr cap) (by linarith)) nonneg h⟩

theorem divergence :
    Tendsto (fun k : ℕ => (4 * ((25:ℝ)/36) * (16/36))^k) atTop atTop := by
  exact tendsto_pow_atTop_atTop_of_one_lt (by norm_num)

section Contract
variable {X : Type} [MetricSpace X] [CompleteSpace X] [Nonempty X]
variable {T : X → X} {B : ℕ} {q : NNReal}

theorem unique_value (h : ContractingWith q (T^[B])) : ∃! v, T v = v := by
  refine ⟨_, h.isFixedPt_fixedPoint_iterate, ?_⟩
  intro y hy
  exact h.fixedPoint_unique ((show IsFixedPt T y from hy).iterate B)

theorem block_converges (h : ContractingWith q (T^[B])) (x : X) :
    Tendsto (fun k : ℕ => (T^[B])^[k] x) atTop (𝓝 (h.fixedPoint (T^[B]))) :=
  h.tendsto_iterate_fixedPoint x

theorem residual (h : ContractingWith q (T^[B]))
    (lip : ∀ x y, dist (T x) (T y) ≤ dist x y) (x : X) :
    dist x (h.fixedPoint (T^[B])) ≤ B * dist x (T x) / (1 - (q : ℝ)) := by
  have bound (n : ℕ) : dist x (T^[n] x) ≤ n * dist x (T x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      have triangle := dist_triangle x (T x) (T (T^[n] x))
      have limit := lip x (T^[n] x)
      push_cast
      linarith
  exact (h.dist_fixedPoint_le x).trans
    (div_le_div_of_nonneg_right (bound B) (le_of_lt h.one_sub_K_pos))

theorem barriers [PartialOrder X] [OrderClosedTopology X] (h : ContractingWith q (T^[B]))
    (mono : Monotone T) {l u : X} (lower : l ≤ T l) (upper : T u ≤ u) :
    l ≤ h.fixedPoint (T^[B]) ∧ h.fixedPoint (T^[B]) ≤ u := by
  have pair (n : ℕ) : l ≤ T^[n] l ∧ T^[n] u ≤ u := by
    induction n with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact ⟨lower.trans (mono ih.1),(mono ih.2).trans upper⟩
  have iter (n : ℕ) : l ≤ (T^[B])^[n] l ∧ (T^[B])^[n] u ≤ u := by
    induction n with
    | zero => exact ⟨le_rfl,le_rfl⟩
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact ⟨(pair B).1.trans ((mono.iterate B) ih.1),
        ((mono.iterate B) ih.2).trans (pair B).2⟩
  exact ⟨ge_of_tendsto (block_converges h l) (Eventually.of_forall fun n => (iter n).1),
    le_of_tendsto (block_converges h u) (Eventually.of_forall fun n => (iter n).2)⟩
end Contract

/-- On a finite-depth graph it suffices to pay the local error once per
remaining level. The successor operator may reverse order. -/
theorem depth_error {X : Type} (rank : X → ℕ) (child : X → X → Prop)
    (drops : ∀ x y, child x y → rank y < rank x)
    (T : (X → ℝ) → X → ℝ) (v w : X → ℝ) (e : ℝ) (pos : 0 ≤ e)
    (fixed : T v = v) (atZero : ∀ x, rank x = 0 → w x = v x)
    (res : ∀ x, |w x - T w x| ≤ e)
    (lip : ∀ x (d : ℝ), 0 ≤ d → (∀ y, child x y → |w y-v y| ≤ d) →
       |T w x - T v x| ≤ d) :
    ∀ x, |w x-v x| ≤ rank x * e := by
  suffices ∀ n : ℕ, ∀ x, rank x ≤ n → |w x-v x| ≤ n * e from
    fun x => this (rank x) x le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [atZero x (by omega)]
    simp
  | succ n ih =>
    intro x hx
    have step := lip x (n * e) (mul_nonneg (Nat.cast_nonneg _) pos)
      (fun y hy => ih y (by have := drops x y hy; omega))
    rw [fixed] at step
    have tri := abs_sub_le (w x) (T w x) (v x)
    push_cast
    linarith [res x]
end DoubleSix.Stochastic

#print axioms DoubleSix.Stochastic.geometric_stop
#print axioms DoubleSix.Stochastic.unique_value
#print axioms DoubleSix.Stochastic.residual
#print axioms DoubleSix.Stochastic.barriers
#print axioms DoubleSix.Stochastic.depth_error
