import DoubleSix.WarpLog

/-! Relative Gaussian approximation as long as the absolute score
difference is little-o of total score to the two-thirds power. -/
namespace DoubleSix.Heat.Warp
open DoubleSix.Bell DoubleSix.Contest DoubleSix.Rational Real Filter Topology
noncomputable section
variable {k : ℕ} {C σ : ℝ} {h : 1 ≤ σ}

theorem roots {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    Tendsto (fun i => √(f i)) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hf.eventually (eventually_ge_atTop (b^2))] with i hi
  exact (le_abs_self b).trans (by simpa only [sqrt_sq_eq_abs] using sqrt_le_sqrt hi)

def Relative (k : ℕ) (h : 1 ≤ σ) :=
  ∀ n m : ℕ → ℕ, (∀ᶠ i in atTop, 0 < n i ∧ 0 < m i) →
    Tendsto (fun i => time (n i) (m i)) atTop atTop →
    Tendsto (fun i => cubic (n i) (m i)) atTop (𝓝 0) →
    Tendsto (fun i => F k (n i) (m i) / tail h (deficit (n i) (m i))) atTop (𝓝 1)

theorem relative (law : Law k h C) (pc : 1 ≤ C) : Relative k h := by
  intro n m live huge small
  let R (i : ℕ) := risk k C (n i) (m i)
  let r (i : ℕ) := F k (n i) (m i) / tail h (deficit (n i) (m i))
  have a : Tendsto (fun i => 256*(K k)^2 / √(√(time (n i) (m i)))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (roots (roots huge))
  have b : Tendsto R atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (a.add (small.const_mul 4)).const_mul C
  have c : Tendsto (fun i => exp 2*(R i+(R i)^2)) atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0),add_zero,mul_zero] using
      (b.add (b.pow 2)).const_mul (exp 2)
  have low : ∀ᶠ i in atTop, |log (r i)| ≤ exp 2*(R i+(R i)^2) := by
    filter_upwards [live] with i q
    exact odds law pc q.1 q.2
  have v : Tendsto (fun i => log (r i)) atTop (𝓝 0) := by
    have d := c.neg
    rw [neg_zero] at d
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' d c
      (low.mono fun _ e => (abs_le.mp e).1) (low.mono fun _ e => (abs_le.mp e).2)
  have e : Tendsto (fun i => exp (log (r i))) atTop (𝓝 (exp 0)) :=
    Real.continuous_exp.continuousAt.tendsto.comp v
  rw [exp_zero] at e
  apply e.congr'
  filter_upwards [live] with i q
  have p : 0 < F k (n i) (m i) :=
    lt_of_lt_of_le (by positivity) (crude k q.1 q.2)
  exact exp_log (div_pos p (positive_tail h _))

theorem solution (k : ℕ) :
    ∃ σ : ℝ, ∃ h : 1 ≤ σ, σ ≤ D k ∧ RatValue σ ∧ (∃ δ, Stable k σ δ) ∧
      (∃ C : ℝ, 1 ≤ C ∧ Law k h C) ∧ Uniform k h ∧ Relative k h ∧ Moderate k σ := by
  obtain ⟨σ,h,hi,rat,g,_,_,A,p,b⟩ := normal_rate k
  obtain ⟨C,pc,t⟩ := law b p g
  exact ⟨σ,h,hi,rat,g,⟨C,pc,t⟩,uniform t pc hi,relative t pc,moderate b p⟩

#print axioms solution
end
end DoubleSix.Heat.Warp
