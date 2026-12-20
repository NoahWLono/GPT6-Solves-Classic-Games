import DoubleSix.GaussModerate
import DoubleSix.HeatSpeed

/-! A two-scale squeeze with a deficit diverging on the square-root
scale but tending to zero on the linear scale. -/
namespace DoubleSix.Bell
open DoubleSix.Heat Real Filter Topology
noncomputable section
variable {σ : ℝ} {h : 1 ≤ σ}

theorem limit_speed {y d f : ℕ → ℝ}
    (high : Tendsto y atTop atTop) (small : Tendsto d atTop (𝓝 0))
    (fit : ∀ᶠ i in atTop, Speed h (y i) (d i) (f i)) :
    Tendsto (fun i => -log (f i)/(y i)^2) atTop (𝓝 (1/(2*σ))) := by
  have sq : Tendsto (fun i => y i ^ 2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [high.eventually (eventually_ge_atTop b),
      high.eventually (eventually_ge_atTop 1)] with i a p
    exact a.trans (by nlinarith)
  have ratio (r : ℝ) : Tendsto (fun i => r/(y i)^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop sq
  have van : Tendsto (fun i => 1/y i) atTop (𝓝 0) := tendsto_const_nhds.div_atTop high
  have l := ((((tendsto_const_nhds (x:=(1:ℝ))).sub small).pow 2).div_const (2*σ)).sub
    (ratio (log 2))
  have r := (((((tendsto_const_nhds (x:=(1:ℝ))).add small).add van).pow 2).div_const (2*σ)).sub
    (ratio (log (coef h/2)))
  simp only [sub_zero,add_zero,one_pow] at l r
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' l r
    (fit.mono fun _ e => e.1) (fit.mono fun _ e => e.2)

theorem apply_speed {y u f : ℕ → ℝ} (B : ℝ)
    (compare : ∀ᶠ i in atTop,
      2 ≤ y i → 2 ≤ coef h*(1+2*(y i)^2) → slack B (u i) ≤ 1/2 →
        Speed h (y i) (slack B (u i)) (f i))
    (high : Tendsto y atTop atTop) (small : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun i => -log (f i)/(y i)^2) atTop (𝓝 (1/(2*σ))) := by
  have z : Tendsto (fun i => slack B (u i)) atTop (𝓝 0) := by
    simpa [slack] using (small.sqrt.const_mul (4*B))
  refine limit_speed (h:=h) high z ?_
  filter_upwards [compare,high.eventually (eventually_ge_atTop 2),
    high.eventually (eventually_ge_atTop (2/coef h)),
    z.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with i e l p t
  apply e l _ t.le
  have q : 2 ≤ y i*coef h := (div_le_iff₀ (coef_pos h)).mp p
  have r : y i ≤ 1+2*(y i)^2 := by nlinarith
  linarith only [q,mul_le_mul_of_nonneg_left r (coef_pos h).le]

#print axioms apply_speed
end
end DoubleSix.Bell
