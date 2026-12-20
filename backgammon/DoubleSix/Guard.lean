import DoubleSix.Sparse

/-! Analytic part of the safety argument. Quantities at time n are
expectations restricted to unflagged live histories. Exit rewards include
the entire continuation of a bounded fallback. -/
namespace DoubleSix.Guard
open Finset Filter Topology

variable {S : Type}

/-- Strict coordinate weights give uniqueness without any differentiability
of the active max/min expressions. -/
theorem unique [Fintype S] (u v h : S → ℝ) (pos : ∀ s, 0 < h s)
    (bound : ∀ d : ℝ, 0 ≤ d → (∀ i, |u i-v i| ≤ h i*d) →
      ∀ i, |u i-v i| ≤ (h i-1)*d) : u = v := by
  classical
  funext j
  let r (s : S) := |u s-v s|/h s
  obtain ⟨i,_,hi⟩ := exists_max_image univ r ⟨j,mem_univ _⟩
  have le (s : S) : |u s-v s| ≤ h s * r i := by
    rw [mul_comm]
    exact (div_le_iff₀ (pos s)).mp (hi s (mem_univ _))
  have d : 0 ≤ r i := div_nonneg (abs_nonneg _) (pos i).le
  have atMax : |u i-v i| = h i * r i := by
    rw [mul_comm]; exact (div_mul_cancel₀ _ (pos i).ne').symm
  have low := bound (r i) d le i
  rw [atMax,sub_mul,one_mul] at low
  have zero : r i = 0 := by linarith
  have hj := le j
  rw [zero,mul_zero] at hj
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hj (abs_nonneg _)))

/-- The series over exits is integrable. A switch costing at most twice
the current stake times eps is paid by the conditional deviation loss. -/
theorem security (mass h flagged plus minus promise : ℕ → ℝ)
    (C eps gap : ℝ)
    (valid : ∀ n, 0 ≤ mass n ∧ 0 ≤ h n ∧ 0 ≤ flagged n ∧ 0 ≤ plus n ∧ 0 ≤ minus n)
    (drift : ∀ n, h (n+1) + mass n ≤ h n)
    (exits : ∀ n, plus n + minus n ≤ C * mass n)
    (small : ∀ n, |promise n| ≤ 3 * mass n)
    (price : 2*eps ≤ gap)
    (localGain : ∀ n, promise n + gap * flagged n ≤
      plus n - minus n + promise (n+1) + 2*eps * flagged n) :
    Summable mass ∧ (∑' n, mass n) ≤ h 0 ∧ Summable plus ∧ Summable minus ∧
      Tendsto promise atTop (𝓝 0) ∧ promise 0 ≤ (∑' n, plus n) - (∑' n, minus n) := by
  have telescope (n : ℕ) : h n + ∑ i ∈ range n, mass i ≤ h 0 := by
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ]; linarith [drift n]
  have total (n : ℕ) : ∑ i ∈ range n, mass i ≤ h 0 :=
    (le_add_of_nonneg_left (valid n).2.1).trans (telescope n)
  have sm := summable_of_sum_range_le (fun n => (valid n).1) total
  have pos : Summable plus := (sm.mul_left C).of_nonneg_of_le
    (fun n => (valid n).2.2.2.1) (fun n =>
      (le_add_of_nonneg_right (valid n).2.2.2.2).trans (exits n))
  have neg : Summable minus := (sm.mul_left C).of_nonneg_of_le
    (fun n => (valid n).2.2.2.2) (fun n =>
      (le_add_of_nonneg_left (valid n).2.2.2.1).trans (exits n))
  have up : Tendsto (fun n => 3 * mass n) atTop (𝓝 0) :=
    (sm.mul_left 3).tendsto_atTop_zero
  have down : Tendsto (fun n => -(3 * mass n)) atTop (𝓝 0) := by simpa using up.neg
  have vanish : Tendsto promise atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le down up
      (fun n => (abs_le.mp (small n)).1) (fun n => (abs_le.mp (small n)).2)
  have protect (n : ℕ) : promise 0 ≤
      (∑ i ∈ range n, plus i) - (∑ i ∈ range n, minus i) + promise n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ]
      have fund := mul_le_mul_of_nonneg_right price (valid n).2.2.1
      linarith [localGain n]
  have law := (pos.hasSum.tendsto_sum_nat.sub neg.hasSum.tendsto_sum_nat).add vanish
  rw [add_zero] at law
  exact ⟨sm,sm.tsum_le_of_sum_range_le total,pos,neg,vanish,
    ge_of_tendsto law (Eventually.of_forall protect)⟩

#print axioms unique
#print axioms security
end DoubleSix.Guard
