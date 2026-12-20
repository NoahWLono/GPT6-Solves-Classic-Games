import DoubleSix.ElimLine

/-! The right endpoint of a nonempty bounded sublevel set is a
zero of one of the nonconstant sections. This includes the case of
a flat interval followed by a violation. -/
namespace DoubleSix.Eliminate
open DoubleSix.Piecewise Function Filter Topology Set

variable {S : Type} {x : S → ℝ} {a : Expr S} {t : ℝ}

theorem line_near {f : ℝ → ℝ} (cont : Continuous f) (ok : f t ≤ 0)
    (l : Line S) (miss : l.1 ≠ 0 → atPoint x t l ≠ 0) :
    ∀ᶠ z in 𝓝 t, f z = atPoint x z l → f z ≤ 0 := by
  have c : Continuous fun z => atPoint x z l := by
    unfold atPoint
    fun_prop
  rcases lt_trichotomy (atPoint x t l) 0 with neg|eq|pos
  · filter_upwards [(c.tendsto t).eventually (gt_mem_nhds neg)] with z h eq
    rw [eq]
    exact le_of_lt h
  · have zero : l.1=0 := Classical.byContradiction fun nz => miss nz eq
    apply Eventually.of_forall
    intro z h
    rw [h]
    simpa [atPoint,zero] using eq.le
  filter_upwards [(cont.tendsto t).eventually_lt (c.tendsto t) (ok.trans_lt pos)] with z h eq
  exact False.elim ((ne_of_lt h) eq)

theorem list_near {f : ℝ → ℝ} (cont : Continuous f) (ok : f t ≤ 0)
    (l : List (Line S)) (miss : ∀ a ∈ l, a.1 ≠ 0 → atPoint x t a ≠ 0) :
    ∀ᶠ z in 𝓝 t, ∀ a ∈ l, f z = atPoint x z a → f z ≤ 0 := by
  induction l with
  | nil => exact Eventually.of_forall fun _ a h => by cases h
  | cons a l ih =>
    have cut := line_near cont ok a (miss a List.mem_cons_self)
    have tail := ih (fun b h => miss b (List.mem_cons_of_mem _ h))
    filter_upwards [cut,tail] with z v w
    intro b hb
    rcases List.mem_cons.mp hb with e|g
    · exact e.symm ▸ v
    exact w b g

variable [DecidableEq S] (k : S)

theorem continuous_slice (x : S → ℝ) (a : Expr S) :
    Continuous (fun t => value (update x k t) a) := by
  apply (cont a).comp
  apply continuous_pi
  intro i
  by_cases e : i=k
  · subst i
    simp
    exact continuous_id
  simp [update,e]
  exact continuous_const

theorem boundary (g : IsGreatest {z | value (update x k z) a ≤ 0} t) :
    ∃ b ∈ choices k a, value x b = t := by
  by_contra! none
  have miss (l : Line S) (m : l ∈ lines k a) (nz : l.1 ≠ 0) : atPoint x t l ≠ 0 := by
    intro eq
    have mem : root l ∈ choices k a := List.mem_map.mpr
      ⟨l,List.mem_filter.mpr ⟨m,decide_eq_true nz⟩,rfl⟩
    exact none _ mem (root_at x nz eq)
  have all := list_near (continuous_slice k x a) g.1 (lines k a) miss
  have e : ∀ᶠ z in 𝓝 t, value (update x k z) a ≤ 0 := by
    filter_upwards [all] with z h
    obtain ⟨l,m,p⟩ := covers k a x z
    exact h l m p
  obtain ⟨u,v,⟨l,r⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp e
  have q : (t+v)/2 ≤ t := g.2 (sub (show (t+v)/2 ∈ Ioo u v from
    ⟨by linarith only [l,r],by linarith only [r]⟩))
  linarith only [q,r]

theorem maximum (yes : {z | value (update x k z) a ≤ 0}.Nonempty)
    (cap : BddAbove {z | value (update x k z) a ≤ 0}) :
    ∃ b ∈ choices k a, IsGreatest {z | value (update x k z) a ≤ 0} (value x b) := by
  let B := {z | value (update x k z) a ≤ 0}
  have closed : IsClosed B := isClosed_le (continuous_slice k x a) continuous_const
  have top : IsGreatest B (sSup B) := ⟨closed.csSup_mem yes cap,fun _ hb => le_csSup cap hb⟩
  obtain ⟨b,m,e⟩ := boundary k top
  exact ⟨b,m,by rwa [e]⟩

#print axioms maximum
end DoubleSix.Eliminate
