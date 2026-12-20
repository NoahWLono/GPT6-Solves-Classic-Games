import DoubleSix.HeatPrice

/-! Though the entire game may have nonunique equilibria, from any one
prize schedule the price is exactly linear along every sufficiently
short ray. The same neighbourhood works in all directions. -/
namespace DoubleSix.Heat
open DoubleSix.Cell DoubleSix.Segment Filter Topology Set
noncomputable section

theorem continuous_H (k : ℕ) : Continuous (H k) := by
  refine continuous_iff_continuousAt.mpr ?_
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  have close : ∀ᶠ w in 𝓝 x, ∀ p : Bool, ∀ i : Fin (D k + 1), |w p i - x p i| < ε/2 := by
    refine eventually_all.mpr fun p => eventually_all.mpr fun i => ?_
    have ct : Continuous (fun w : Prize => w p i) :=
      (continuous_apply (i:ℕ)).comp (continuous_apply p)
    simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (ct.continuousAt (x:=x))
      (ε/2) (half_pos pos)
  filter_upwards [close] with w cl
  have upper : H k w ≤ H k x + ε/2 := by
    refine near fun p i _ hi => ?_
    have e : w p i - x p i < ε/2 := (abs_lt.mp (cl p ⟨i,Nat.lt_succ_of_le hi⟩)).2
    linarith only [e]
  have lower : H k x ≤ H k w + ε/2 := by
    refine near fun p i _ hi => ?_
    have e : -(ε/2) < w p i - x p i := (abs_lt.mp (cl p ⟨i,Nat.lt_succ_of_le hi⟩)).1
    linarith only [e]
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

theorem star (k : ℕ) (p : Prize) :
    ∀ᶠ q in 𝓝 p, ∀ t, 0 ≤ t → t ≤ 1 → H k (combine t p q) = mix t (H k p) (H k q) := by
  have pieces : Pieces combine (H k) := Cell.price (fun _ _ => true) k
  obtain ⟨I,fin,tag,h⟩ := pieces
  have close : ∀ᶠ q in 𝓝 p, ∀ i : I, tag q = i → p ∈ closure {a | tag a = i} := by
    apply eventually_all.mpr
    intro i
    by_cases yes : p ∈ closure {a | tag a = i}
    · exact Eventually.of_forall fun _ _ => yes
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds yes] with q hq e
    exact False.elim (hq (subset_closure e))
  filter_upwards [close] with q cl t ht one
  have c : Continuous (fun a : Prize => combine t a q) := by
    refine continuous_pi fun j => continuous_pi fun s => ?_
    have cf : Continuous (fun a : Prize => a j s) := (continuous_apply s).comp (continuous_apply j)
    exact (continuous_const.mul cf).add continuous_const
  have closed : IsClosed {a | H k (combine t a q) = mix t (H k a) (H k q)} :=
    isClosed_eq ((continuous_H k).comp c)
      ((continuous_const.mul (continuous_H k)).add continuous_const)
  exact closure_minimal (fun a eq => h a q eq t ht one) closed (cl (tag q) rfl)

#print axioms star
end
end DoubleSix.Heat
