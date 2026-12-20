import DoubleSix.ConeFixed

/-! A necessary and sufficient test for ambiguity in a frozen block.
The price spread when it passes is exactly the length of the clipping
interval. -/
namespace DoubleSix.PassBlock
noncomputable section

def Branching (s t : Data) : Prop := ∃ x y z w, Pair s t x y ∧ Pair s t z w ∧ x < z

def Exposed (s t : Data) : Prop :=
  ends s t < starts s t ∧ 1 ≤ slope s t ∧
  bias s t + slope s t * ends s t ≤ ends s t ∧
  starts s t ≤ bias s t + slope s t * starts s t

variable {s t : Data} {x y : ℝ}
theorem Pair.turn (a : Pair s t x y) : Pair t s y x := ⟨a.second,a.first⟩

variable (h : Transient s t)
include h
theorem Branching.turn (p : Branching s t) : Branching t s := by
  obtain ⟨x,y,z,w,a,b,l⟩ := p
  refine ⟨w,z,y,x,b.turn,a.turn,?_⟩
  by_contra! k
  exact (not_le.mpr l) (((simplify h z w).mp b.first).le.trans
    ((antitone _ _ h.left k).trans_eq ((simplify h x y).mp a.first).symm))

theorem exposed : Branching s t ↔ Exposed s t := by
  constructor
  · rintro ⟨x,y,z,w,a,b,l⟩
    exact two_roots (ordered h) l ((combined h).mp a).1 ((combined h).mp b).1
  rintro ⟨e,_,k,j⟩
  refine ⟨ends s t,response t s (ends s t),starts s t,response t s (starts s t),
    (combined h).mpr ⟨(lower_root e).mpr k,rfl⟩,
    (combined h).mpr ⟨(upper_root e).mpr j,rfl⟩,e⟩

theorem uncertain : Branching s t ↔ low t s < high s t := by
  constructor
  · rintro ⟨x,y,z,w,a,b,l⟩
    exact lt_of_le_of_lt ((bounds h.turn a.turn).2) (l.trans_le (bounds h b).1)
  exact fun l => ⟨_,_,_,_,(solution h.turn).turn,solution h,l⟩

theorem room (a : Pair s t x y) :
    ends s t ≤ x ∧ x ≤ starts s t := by
  have g := ((combined h).mp a).1
  exact ⟨(clip_mem (ordered h) _).1.trans_eq g.symm,
    g.le.trans (clip_mem (ordered h) _).2⟩

theorem spread (p : Branching s t) :
    low t s=ends s t ∧ high s t=starts s t := by
  obtain ⟨e,_,k,j⟩ := (exposed h).mp p
  have a : Pair s t (ends s t) (response t s (ends s t)) :=
    (combined h).mpr ⟨(lower_root e).mpr k,rfl⟩
  have b : Pair s t (starts s t) (response t s (starts s t)) :=
    (combined h).mpr ⟨(upper_root e).mpr j,rfl⟩
  exact ⟨le_antisymm (bounds h.turn a.turn).2 (room h (solution h.turn).turn).1,
    le_antisymm (room h (solution h)).2 (bounds h b).1⟩

theorem one_pair (p : ¬Branching s t) (a : Pair s t x y) :
    x=high s t ∧ y=low s t := by
  have k := bounds h a
  have g : x=high s t := k.1.eq_or_lt.resolve_right
    (fun l => p ⟨_,_,_,_,a,solution h,l⟩)
  exact ⟨g,((combined h).mp a).2.trans (congrArg (response t s) g)⟩

#print axioms exposed
#print axioms spread
#print axioms one_pair
end
end DoubleSix.PassBlock
