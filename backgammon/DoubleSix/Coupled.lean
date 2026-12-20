import DoubleSix.Forced

/-! Several lower score sequences can occur simultaneously, each with
its own inhomogeneous term. The finite tests use successive differences
relative to the same nonnegative recurrence. They need no bounds on roots
or assumption on strictness, and the stencil coefficients may be signed. -/
namespace DoubleSix.Series

noncomputable def residual (h x : Reward) : Reward := fun n =>
  x n - dot h (window x n)

def Seeds (K : ℕ) (x : Reward) : Prop :=
  ∀ i, K ≤ i → i < K+6 → 0 ≤ x i

/-- Six seeds at each depth, with the final sequence homogeneous. -/
def Ladder (h : Reward) (K : ℕ) : ℕ → Reward → Prop
  | 0, x => Seeds K x ∧ Follows h (K+6) x
  | q+1, x => Seeds K x ∧ Ladder h K q (residual h x)

variable {K N q : ℕ} {h x y : Reward}

theorem Ladder.positive (cert : Ladder h K q x)
    (hh : ∀ j, Award j → 0 ≤ h j) : ∀ i, K ≤ i → 0 ≤ x i := by
  induction q generalizing x with
  | zero =>
    rw [Ladder] at cert
    exact cert.2.positive hh cert.1
  | succ q rec =>
    rw [Ladder] at cert
    have diff := rec cert.2
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      by_cases g : i < K+6
      · exact cert.1 i hi g
      refine le_trans (dot_nonneg hh ?_) (sub_nonneg.mp (diff i hi))
      intro j hj
      unfold Award at hj
      exact ih (i-j) (by omega) (by omega)

/-- A proposed recurrence only has to hold where its tests pass.
The offsets are known from lower scores. Only positive lags in the
new unknown sequence x are allowed in the tests. -/
theorem coupled_stationary {ι : Type*}
    (hh : ∀ j, Award j → 0 ≤ h j)
    (p : ι → Stencil) (offset : ι → Reward)
    (range : ∀ a, ∀ t ∈ p a, 0 < t.1 ∧ N + t.1 ≤ K+6)
    (secure : ∀ i, N ≤ i → (∀ a, 0 ≤ basket (p a) x i + offset a i) →
      x i = dot h (window x i) + y i)
    (base : ∀ i, N ≤ i → i < K+6 → ∀ a, 0 ≤ basket (p a) x i + offset a i)
    (force : ∀ a, Ladder h K q (fun i => basket (p a) y i + residual h (offset a) i))
    (start : N ≤ K) :
    ∀ i, N ≤ i → (∀ a, 0 ≤ basket (p a) x i + offset a i) ∧
      x i = dot h (window x i) + y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    suffices good : ∀ a, 0 ≤ basket (p a) x i + offset a i from
      ⟨good,secure i hi good⟩
    by_cases b : i < K+6
    · exact base i hi b
    intro a
    have step : ∀ t ∈ p a, x (i-t.1) = dot h (window x (i-t.1)) + y (i-t.1) := by
      intro t ht
      have ht' := range a t ht
      exact (ih _ (by omega) (by omega)).2
    have eq : offset a i = dot h (window (offset a) i) + residual h (offset a) i :=
      by rw [residual,add_sub_cancel]
    rw [basket_step (p a) step,eq,add_add_add_comm,← dot_add]
    refine add_nonneg (dot_nonneg hh ?_) ((force a).positive hh i (by omega))
    intro j hj
    unfold Award at hj
    exact (ih (i-j) (by omega) (by omega)).1 a

#print axioms Ladder.positive
#print axioms coupled_stationary
end DoubleSix.Series
