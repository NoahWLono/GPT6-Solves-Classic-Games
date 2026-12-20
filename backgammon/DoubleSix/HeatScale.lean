import DoubleSix.HeatRoot

/-! The opening test admits a two-sided neutral segment.
In particular the answer is independent of the test scale once it
is small enough. The proof uses finite labels only for the one game. -/
namespace DoubleSix.Heat
open DoubleSix.Cell DoubleSix.Segment Filter Topology Set
noncomputable section

def Stable (k : ℕ) (σ δ : ℝ) : Prop :=
  0 < δ ∧ ∀ u : ℝ, |u| ≤ δ → H k (test u σ) = 0

theorem radius (k : ℕ) : ∃ u : ℝ, 0 < u ∧ ∀ σ ∈ Icc (1:ℝ) (D k:ℝ),
    ∀ t, 0 ≤ t → t ≤ 1 → H k (test (t*u) σ) = t*H k (test u σ) := by
  let f : ℝ × ℝ → Prize := fun w p j => z p j + w.1*(j:ℝ)^2 - w.2*j
  have c : Continuous f := by
    refine continuous_pi fun p => continuous_pi fun j => ?_
    exact (continuous_const.add (continuous_fst.mul continuous_const)).sub
      (continuous_snd.mul continuous_const)
  have c0 : Tendsto f (𝓝 (0,0)) (𝓝 z) := by
    have e : f (0,0) = z := by ext p j; simp [f]
    rw [← e]
    exact c.continuousAt
  obtain ⟨ε,pos,ball⟩ := Metric.mem_nhds_iff.mp (c0.eventually (star k z))
  let u := ε/((D k:ℝ)+1)
  have hu : 0 < u := by unfold u; positivity
  have eq : u*((D k:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
  refine ⟨u,hu,?_⟩
  rintro σ ⟨l,r⟩ t ht one
  have b : (u,u*σ) ∈ Metric.ball ((0,0) : ℝ × ℝ) ε := by
    simp only [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,
      abs_of_pos hu,abs_of_pos (mul_pos hu (zero_lt_one.trans_le l)),max_lt_iff]
    constructor <;> nlinarith [mul_nonneg hu.le (show 0 ≤ (D k:ℝ) by positivity)]
  have e := ball b t ht one
  have same : f (u,u*σ) = test u σ := by funext p j; dsimp [f,test]; ring
  have along : combine t z (test u σ) = test (t*u) σ := by
    funext p j
    simp only [combine,mix,test]
    ring
  change H k (combine t z (f (u,u*σ))) = mix t (H k z) (H k (f (u,u*σ))) at e
  rwa [same,along,fair,mix,mul_zero,zero_add] at e

theorem stable (k : ℕ) : ∃ σ δ, σ ∈ Icc (1:ℝ) (D k:ℝ) ∧ Stable k σ δ := by
  obtain ⟨δ,hδ,line⟩ := radius k
  obtain ⟨σ,hs,e⟩ := neutral k hδ
  have side (u : ℝ) (hu : 0 ≤ u) (h : u ≤ δ) : H k (test u σ) = 0 := by
    have l := line σ hs (u/δ) (div_nonneg hu hδ.le) ((div_le_one hδ).mpr h)
    rwa [div_mul_cancel₀ _ hδ.ne',e,mul_zero] at l
  refine ⟨σ,δ,hs,hδ,?_⟩
  intro u hu
  rcases le_total 0 u with h|h
  · exact side u h ((le_abs_self _).trans hu)
  rw [← neg_neg u,mirror,side (-u) (neg_nonneg.mpr h) ((neg_le_abs _).trans hu),neg_zero]

theorem determined {k : ℕ} {σ δ τ η : ℝ} (s : Stable k σ δ) (t : Stable k τ η) : σ = τ := by
  have p := lt_min s.1 t.1
  exact unique p (s.2 _ (by rw [abs_of_pos p]; exact min_le_left _ _))
    (t.2 _ (by rw [abs_of_pos p]; exact min_le_right _ _))

#print axioms stable
#print axioms determined
end
end DoubleSix.Heat
