import DoubleSix.GaussDecay
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! Differentiation from the area bounds, including the join at 0. -/
namespace DoubleSix.Bell
open Real Set Filter Topology
noncomputable section
variable {σ x y : ℝ} (h : 1 ≤ σ)

theorem half_slope (hx : 0 ≤ x) (xy : x < y) :
    (kernel h).g y ≤ (primitive h y - primitive h x)/(y-x) ∧
    (primitive h y - primitive h x)/(y-x) ≤ (kernel h).g x := by
  simp only [primitive,if_pos hx,if_pos (hx.trans xy.le),
    le_div_iff₀ (sub_pos.mpr xy),div_le_iff₀ (sub_pos.mpr xy)]
  constructor <;> linarith only [(kernel h).lower hx xy.le,(kernel h).upper hx xy.le]

def SlopeBounds (h : 1 ≤ σ) (x y : ℝ) :=
  min ((kernel h).g x) ((kernel h).g y) ≤ slope (primitive h) x y ∧
  slope (primitive h) x y ≤ max ((kernel h).g x) ((kernel h).g y)

theorem side (hx : 0 ≤ x) (hy : 0 ≤ y) (ne : y ≠ x) : SlopeBounds h x y := by
  unfold SlopeBounds
  rw [slope_def_field]
  rcases lt_or_gt_of_ne ne with l|l
  · rw [← neg_sub (primitive h x) (primitive h y),← neg_sub x y,neg_div_neg_eq]
    exact ⟨(min_le_left _ _).trans (half_slope h hy l).1,
      (half_slope h hy l).2.trans (le_max_right _ _)⟩
  exact ⟨(min_le_right _ _).trans (half_slope h hx l).1,
    (half_slope h hx l).2.trans (le_max_left _ _)⟩

theorem opposite (hx : x ≤ 0) (hy : y ≤ 0) (ne : y ≠ x) : SlopeBounds h x y := by
  have v := side h (neg_nonneg.mpr hx) (neg_nonneg.mpr hy) (fun he => ne (neg_injective he))
  unfold SlopeBounds at *
  rw [slope_def_field,even,even,odd,odd,neg_sub_neg,neg_sub_neg] at v
  rw [slope_def_field,← neg_sub (primitive h x) (primitive h y),← neg_sub x y,neg_div_neg_eq]
  exact v

theorem derivative_area (x : ℝ) : HasDerivAt (primitive h) ((kernel h).g x) x := by
  have c : Continuous (kernel h).g := by
    exact (continuous_neg.comp ((continuous_id.pow 2).div_const (2*σ))).rexp
  have e : Tendsto (kernel h).g (𝓝[≠] x) (𝓝 ((kernel h).g x)) :=
    c.continuousAt.mono_left nhdsWithin_le_nhds
  have l : Tendsto (fun y => min ((kernel h).g x) ((kernel h).g y)) (𝓝[≠] x)
      (𝓝 ((kernel h).g x)) := by simpa using (tendsto_const_nhds (x:=(kernel h).g x)).min e
  have r : Tendsto (fun y => max ((kernel h).g x) ((kernel h).g y)) (𝓝[≠] x)
      (𝓝 ((kernel h).g x)) := by simpa using (tendsto_const_nhds (x:=(kernel h).g x)).max e
  have g : ∀ᶠ y in 𝓝[≠] x, SlopeBounds h x y := by
    rcases lt_trichotomy x 0 with z|rfl|z
    · filter_upwards [self_mem_nhdsWithin,
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds z)] with y ne t
      exact opposite h z.le (le_of_lt t) ne
    · filter_upwards [self_mem_nhdsWithin] with y ne
      rcases le_total 0 y with p|p
      · exact side h le_rfl p ne
      exact opposite h le_rfl p ne
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds z)] with y ne t
    exact side h z.le (le_of_lt t) ne
  exact hasDerivAt_iff_tendsto_slope.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' l r (g.mono fun _ u => u.1) (g.mono fun _ u => u.2))

theorem derivative_tail (x : ℝ) : HasDerivAt (tail h) (-(density h x)) x := by
  exact ((derivative_area h x).const_mul (coef h)).const_sub _

theorem derivative_density (x : ℝ) :
    HasDerivAt (density h) (-(density h x)*(1/σ)*x) x := by
  have g := (((((hasDerivAt_id' x).pow 2).div_const (2*σ)).neg).exp).const_mul (coef h)
  refine g.congr_deriv ?_
  simp only [density,kernel]
  norm_num
  ring

#print axioms derivative_tail
#print axioms derivative_density
end
end DoubleSix.Bell
