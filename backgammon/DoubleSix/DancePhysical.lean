import DoubleSix.DanceDecision
import DoubleSix.Symmetry

/-! Eliminate checker labels. Either named roller can commit to rolling
at every physically symmetric five-point closure, in both money games. -/
namespace DoubleSix.Dance
open Unlimited Full Cash Cash.Board Rules Symmetry
noncomputable section
variable {j : Bool} (v : Solution j) {b : Position}

structure Matched (b : Position) : Prop where
  same : List.Perm b.val.1 b.val.2
  bar : 25 ∈ b.val.1
  made : ∀ i ∈ Bear.dice, i ≠ hole b → 2 ≤ b.val.2.count i

theorem displayed (h : Matched b) : ∃ t : Position, Perm b.val t.val ∧ Five t := by
  let z : Rules.Board := (b.val.2,b.val.2)
  have g : Perm b.val z := ⟨h.same,.refl _⟩
  let t : Position := ⟨z,g.valid.mp b.property.1,g.unlock.mp b.property.2.1,
    mt g.live.mpr b.property.2.2⟩
  exact ⟨t,g,rfl,h.same.mem_iff.mp h.bar,h.made⟩

theorem possible (f : Five b) : Allows b.val (hole b) 25 := by
  have same : b.val.2 = b.val.1 := congrArg Prod.fst f.equal
  have some := b.property.2.1 f.bar (by rw [same];exact f.bar)
  rw [f.equal,or_self] at some
  obtain ⟨d,h⟩ := some
  have u : d ∈ Bear.dice := by
    have l := h.1
    have r := h.2.1
    simp [Bear.dice]
    omega
  suffices hole b=d by rw [this]; exact h
  by_contra q
  have k := f.made d u (Ne.symm q)
  have r := h.2.1
  have w := h.2.2.2.2.2.2
  rw [if_pos (by omega : d<25), show 25-(25-d)=d by omega] at w
  omega

theorem no_labels : Invariant v.low ∧ Invariant v.high := by
  obtain ⟨a,c,e⟩ := normalized_extrema j
  have l : a = v.low := by
    have box := fun s => abs_le.mp (Cash.Board.box v.least.1 s)
    exact le_antisymm (e.covers _ (fun s => (box s).1) (fun s => (box s).2)
      v.least.1).1 (v.least.2 e.lowEq)
  have r : c = v.high := by
    have box := fun s => abs_le.mp (Cash.Board.box v.greatest.1 s)
    exact le_antisymm (v.greatest.2 e.highEq)
      (e.covers _ (fun s => (box s).1) (fun s => (box s).2) v.greatest.1).2
  rw [← l,← r]
  exact extremes j e

theorem removes_labels : Invariant (R j v.low) := by
  apply Symmetry.step _ (no_labels v).1
  intro p c a t g
  simp only [Executable.terms,unitRoll,factor_perm g]

theorem physical (h : Matched b) :
    v.low (ours b false) = R j v.low (ours b false) ∧
    v.high (ours b true) = R j v.high (ours b true) := by
  obtain ⟨t,perm,f⟩ := displayed h
  have a : v.low (ours b false) = R j v.low (ours b false) :=
    ((no_labels v).1 _ _ perm false (some false)).trans
      ((waits_for_roll v f).trans (removes_labels v _ _ perm _ _).symm)
  refine ⟨a,?_⟩
  rw [← names v,Mirror.rolled] at a
  exact neg_inj.mp a

theorem commit (h : Matched b) :
    IsGreatest (Entry.guarantees (table j) false (roll j (ours b false))) (v.low (ours b false)) ∧
    IsGreatest (Entry.guarantees (table j) true (roll j (ours b true))) (-v.high (ours b true)) := by
  have a := (phases v _ (.rolling (ours b false))).2.2.1
  have c := (phases v _ (.rolling (ours b true))).2.2.2.1
  rw [roll_price,← (physical v h).1] at a
  rw [roll_price,← (physical v h).2] at c
  exact ⟨a,c⟩

#print axioms possible
#print axioms commit
end
end DoubleSix.Dance
