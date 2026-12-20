import DoubleSix.Lagged

/-! Verification with a lower-score forcing term. An actual opening need
satisfy the proposed recurrence only where every comparison succeeds.
A second six-score test establishes this condition by induction, even
for signed linear comparisons involving lags much longer than six. -/
namespace DoubleSix.Series

abbrev Stencil := List (ℕ × ℝ)

noncomputable def basket : Stencil → Reward → Reward
  | [], _ => fun _ => 0
  | (j,a)::p, x => fun n => a*x (n-j) + basket p x n

variable {N K n : ℕ} {h x y : Reward}

theorem follows_zero (h N) : Follows h N (fun _ => 0) := by
  intro i _
  simp only [dot,window,mul_zero,add_zero]

theorem basket_step (p : Stencil)
    (rec : ∀ t ∈ p, x (n-t.1) = dot h (window x (n-t.1)) + y (n-t.1)) :
    basket p x n = dot h (window (basket p x) n) + basket p y n := by
  induction p with
  | nil => simp [basket,dot,window]
  | cons t p ih =>
    rcases t with ⟨j,a⟩
    have step := rec (j,a) List.mem_cons_self
    have rest := ih fun t ht => rec t (List.mem_cons_of_mem _ ht)
    have e : window (basket ((j,a)::p) x) n =
        fun k => a * window x (n-j) k + window (basket p x) n k := by
      funext k
      simp only [basket,window,Nat.sub_sub,Nat.add_comm k j]
    rw [e,dot_add,dot_mul,basket,basket]
    simp only at step ⊢
    rw [step,rest,mul_add]
    ac_rfl

theorem Follows.basket (f : Follows h N x) (p : Stencil)
    (late : ∀ t ∈ p, N+t.1 ≤ K) : Follows h K (Series.basket p x) := by
  induction p with
  | nil => exact follows_zero _ _
  | cons t p ih =>
    rcases t with ⟨j,a⟩
    exact ((f.lag j (late _ List.mem_cons_self)).scale a).add
      (ih fun t ht => late t (List.mem_cons_of_mem _ ht))

theorem Follows.positive (f : Follows h (K+6) x)
    (hh : ∀ j, Award j → 0 ≤ h j)
    (seed : ∀ i, K ≤ i → i < K+6 → 0 ≤ x i) :
    ∀ i, K ≤ i → 0 ≤ x i :=
  (follows_zero _ _).dominates f hh le_rfl seed

variable {ι : Type*}

/-- y is the increment coming from already solved smaller opposing scores.
The comparison at n is a signed combination of earlier awards plus an
offset from the solved scores. For the three-away application, take
y n = b₂ C n and offsets linear in P and C. -/
theorem forced_stationary
    (hh : ∀ j, Award j → 0 ≤ h j)
    (p : ι → Stencil) (offset : ι → Reward)
    (fy : Follows h N y) (fo : ∀ a, Follows h (K+6) (offset a))
    (range : ∀ a, ∀ t ∈ p a, 0 < t.1 ∧ N + t.1 ≤ K+6)
    (secure : ∀ i, N ≤ i → (∀ a, 0 ≤ basket (p a) x i + offset a i) →
      x i = dot h (window x i) + y i)
    (base : ∀ i, N ≤ i → i < K+6 → ∀ a, 0 ≤ basket (p a) x i + offset a i)
    (force : ∀ i, K ≤ i → i < K+6 → ∀ a, 0 ≤ basket (p a) y i)
    (start : N ≤ K) :
    ∀ i, N ≤ i → (∀ a, 0 ≤ basket (p a) x i + offset a i) ∧
      x i = dot h (window x i) + y i := by
  have aux (a : ι) := (fy.basket (p a) (K:=K+6) fun t ht =>
    (range a t ht).2).positive hh (fun j hj h' => force j hj h' a)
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
    rw [basket_step (p a) step,fo a i (by omega),add_right_comm,← dot_add]
    refine add_nonneg (dot_nonneg hh ?_) (aux a i (by omega))
    intro j hj
    unfold Award at hj
    exact (ih (i-j) (by omega) (by omega)).1 a

#print axioms basket_step
#print axioms forced_stationary
end DoubleSix.Series
