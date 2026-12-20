import DoubleSix.CenterRate

/-! At each centered state the two ordinary cap subsequences have
explicit limits. The test for convergence is equality of two prices
in stopping games with selected take values. -/
namespace DoubleSix.Center
open Cash.Pivot.Whole CapParity
open Filter Topology
noncomputable section

theorem approaches (j b : Bool) (s : State) (z : ℕ → ℕ)
    (infinite : Tendsto z atTop atTop)
    (agrees : ∀ n, limit j (last false (z n)) s = limit j b s) :
    Tendsto (fun n => start j (z n) s) atTop (𝓝 (limit j b s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have upper := ((radius_zero j ⟨15,rfl⟩).comp infinite).const_mul 2
  rw [mul_zero] at upper
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds upper
    (fun _ => dist_nonneg) (fun n => ?_)
  change dist (start j (z n) s) (limit j b s) ≤ _
  rw [Real.dist_eq,← agrees n]
  exact estimate j _ _ _

theorem parity (j b : Bool) (s : State) :
    Tendsto (fun n => start j (CapParity.index b false n) s) atTop (𝓝 (limit j b s)) :=
  approaches j b s _ (indices b false) (fun n => by rw [index_last])

theorem converges (j : Bool) (s : State) :
    (∃ x, Tendsto (fun n => start j n s) atTop (𝓝 x)) ↔ limit j false s = limit j true s := by
  constructor
  · rintro ⟨x,h⟩
    have a := tendsto_nhds_unique (parity j false s) (h.comp (indices false false))
    have b := tendsto_nhds_unique (parity j true s) (h.comp (indices true false))
    exact a.trans b.symm
  intro h
  refine ⟨_,approaches j false s id tendsto_id (fun n => ?_)⟩
  cases last false (id n)
  · rfl
  exact h.symm

#print axioms parity
#print axioms converges
end
end DoubleSix.Center
