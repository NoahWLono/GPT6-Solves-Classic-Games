import DoubleSix.CashStandard
import DoubleSix.CapUnique

/-! Operational meaning of the cap convergence test. -/
namespace DoubleSix.Cash.Board
open DoubleSix.Unlimited DoubleSix.CapParity Filter Topology

variable {j : Bool}

theorem Solution.every (v : Solution j) :
    (∀ s, saddle (table j) s) ↔ CapParity.unique j := by
  constructor
  · intro ok
    refine ⟨v.low, v.least.1,?_⟩
    intro x hx
    funext s
    exact le_antisymm ((v.greatest.2 hx s).trans ((v.saddle_iff s).mp (ok s)).ge)
      (v.least.2 hx s)
  intro u s
  exact (v.saddle_iff s).mpr (congrFun (u.unique v.least.1 v.greatest.1) s)

theorem global (j : Bool) :
    (∀ s, saddle (table j) s) ↔ stableTakes j := by
  obtain ⟨v⟩ := solution j
  exact v.every.trans (test j)

theorem local_owned (j : Bool) (s : Node) (i : Bool) :
    saddle (table j) (loc s i) ↔
      ∃ z, Tendsto (fromOwned j s i) atTop (𝓝 z) := by
  obtain ⟨v⟩ := solution j
  obtain ⟨a,b,h,r⟩ := limits j
  obtain ⟨u,w,e,l,g⟩ := Personal.limits j
  have eq : u=a := tendsto_nhds_unique e.lower h.lower
  have qb : w=b := tendsto_nhds_unique e.upper h.upper
  have al : v.low = a := le_antisymm (v.least.2 h.lowEq) (by
    rw [← eq]
    exact le_of_tendsto l (Eventually.of_forall fun n t =>
      (Personal.extremal_bound j v.least.1 n t).1))
  have bh : v.high = b := le_antisymm (by
    rw [← qb]
    exact ge_of_tendsto g (Eventually.of_forall fun n t =>
      (Personal.extremal_bound j v.greatest.1 n t).2)) (v.greatest.2 h.highEq)
  rw [v.saddle_iff,al,bh]
  exact (r s i).2.2.2.2.symm

theorem local_take (j : Bool) (s : Node) :
    saddle (table j) (afterTake s) ↔
      ∃ z, Tendsto (fun n => symmetric j n (afterTake s)) atTop (𝓝 z) :=
  local_owned j s (!s.2.1)

theorem all_by_takes (j : Bool) :
    (∀ s, saddle (table j) s) ↔ ∀ s, saddle (table j) (afterTake s) :=
  (global j).trans (forall_congr' fun s => (local_take j s).symm)

#print axioms local_owned
#print axioms global
end DoubleSix.Cash.Board
