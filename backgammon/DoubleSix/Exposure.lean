import DoubleSix.Mass

/-! A finite sufficient test for eventual agreement of the scaled values.
Only cross policies attaining the root have to carry a one-point atom. -/
namespace DoubleSix.Series

structure Exposure (G : Opening) (L : ℝ) : Prop where
  witnesses : ∃ d : List Reward,
    (∀ c ∈ d, mass c = 1 → 0 < c 1) ∧
    (∀ v, (∀ j, Award j → L ≤ v j ∧ v j ≤ 1) →
      (∃ c ∈ d, Nonneg c ∧ dot c v ≤ G v ∧ 1 ≤ mass c) ∧
      (∃ c ∈ d, Nonneg c ∧ G v ≤ dot c v ∧ mass c ≤ 1))

theorem tiny {α : Type*} (f : α → ℝ) (d : List α)
    (h : ∀ i ∈ d, 0 < f i) : ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧ ∀ i ∈ d, a ≤ f i := by
  induction d with
  | nil => exact ⟨1,zero_lt_one,le_rfl,by simp⟩
  | cons c d ih =>
    obtain ⟨a,p,u,m⟩ := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    refine ⟨min a (f c),lt_min p (h c (List.mem_cons_self)),(min_le_left _ _).trans u,?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl|g
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (m i g)

theorem Exposure.atom {G L} (e : Exposure G L) (pl : 0 < L) : ∃ a, Atom G a L := by
  obtain ⟨d,good,w⟩ := e.witnesses
  let f := fun c => if mass c < 1 then 1-mass c
    else if 1 < mass c then L*(mass c-1) else c 1
  have positive (c) (hc : c ∈ d) : 0 < f c := by
    unfold f
    split
    · exact sub_pos.mpr (by assumption)
    split
    · exact mul_pos pl (sub_pos.mpr (by assumption))
    exact good c hc (le_of_not_gt (by assumption) |>.antisymm (le_of_not_gt (by assumption)))
  obtain ⟨a,p,u,m⟩ := tiny f d positive
  refine ⟨a,pl.le,p,u,?_,?_⟩
  · intro v hv
    obtain ⟨c,hc,g,k,r⟩ := (w v hv).1
    have z := m c hc
    rw [show f c = _ from if_neg (not_lt.mpr r)] at z
    refine ⟨c,g,k,r,?_⟩
    split at z
    · exact Or.inr z
    · exact Or.inl z
  · intro v hv
    obtain ⟨c,hc,g,k,r⟩ := (w v hv).2
    have z := m c hc
    unfold f at z
    refine ⟨c,g,k,r,?_⟩
    split at z
    · exact Or.inr z
    rw [if_neg (not_lt.mpr r)] at z
    exact Or.inl z

#print axioms Exposure.atom
end DoubleSix.Series
