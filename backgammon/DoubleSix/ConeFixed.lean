import DoubleSix.StaticSolve

/-! The exact set of roots of the one-dimensional clipped affine equation.
The slope-one case can admit an interval, never exactly two roots. -/
namespace DoubleSix.PassBlock
noncomputable section
variable {a b c d x y : ℝ}

theorem lower_root (ab : a < b) :
    a=clip a b (c+d*a) ↔ c+d*a ≤ a := by
  unfold clip
  rw [le_antisymm_iff,max_le_iff,min_le_iff]
  simp [not_le.mpr ab]

theorem upper_root (ab : a < b) :
    b=clip a b (c+d*b) ↔ b ≤ c+d*b := by
  unfold clip
  rw [le_antisymm_iff,le_max_iff,le_min_iff,max_le_iff]
  simp [not_le.mpr ab,ab.le]

theorem interior_root (xa : a < x) (xb : x < b) :
    x=clip a b (c+d*x) ↔ x=c+d*x := by
  unfold clip
  rw [le_antisymm_iff,le_max_iff,le_min_iff,max_le_iff,min_le_iff]
  simp [not_le.mpr xa,not_le.mpr xb,xa.le,xb.le,le_antisymm_iff.symm]

theorem two_roots (ab : a ≤ b) (xy : x < y)
    (rx : x=clip a b (c+d*x)) (ry : y=clip a b (c+d*y)) :
    a < b ∧ 1 ≤ d ∧ c+d*a ≤ a ∧ b ≤ c+d*b := by
  have ax := (clip_mem ab (c+d*x)).1.trans_eq rx.symm
  have yb := ry.le.trans (clip_mem ab (c+d*y)).2
  have aa : c+d*x ≤ x :=
    (min_le_iff.mp ((max_le_iff.mp rx.ge).2)).resolve_left
      (not_le.mpr (xy.trans_le yb))
  have bb : y ≤ c+d*y :=
    (le_min_iff.mp ((le_max_iff.mp ry.le).resolve_left
      (not_le.mpr (ax.trans_lt xy)))).2
  have dd : 1 ≤ d := by
    by_contra! lt
    linarith [mul_pos (sub_pos.mpr lt) (sub_pos.mpr xy)]
  exact ⟨(ax.trans_lt xy).trans_le yb,dd,
    by linarith [mul_nonneg (sub_nonneg.mpr dd) (sub_nonneg.mpr ax)],
    by linarith [mul_nonneg (sub_nonneg.mpr dd) (sub_nonneg.mpr yb)]⟩

theorem zero_bias (ab : a ≤ b) (xy : x < y)
    (rx : x=clip a b (c+1*x)) (ry : y=clip a b (c+1*y)) :
    c=0 ∧ ∀ z, z=clip a b (c+1*z) ↔ a ≤ z ∧ z ≤ b := by
  obtain ⟨_,_,l,h⟩ := two_roots ab xy rx ry
  have eq : c=0 := by linarith
  refine ⟨eq,?_⟩
  intro z
  rw [eq,one_mul,zero_add]
  constructor
  · intro e
    exact ⟨(clip_mem ab z).1.trans_eq e.symm,e.le.trans (clip_mem ab z).2⟩
  rintro ⟨p,q⟩
  rw [clip,min_eq_right q,max_eq_right p]

theorem at_most_three (ab : a ≤ b) (t : 1 < d) (r : x=clip a b (c+d*x)) :
    x=a ∨ x=b ∨ x=c/(1-d) := by
  have l := (clip_mem ab _).1.trans_eq r.symm
  have h := r.le.trans (clip_mem ab _).2
  rcases l.eq_or_lt with e | lo
  · exact .inl e.symm
  rcases h.eq_or_lt with e | hi
  · exact .inr (.inl e)
  refine .inr (.inr ?_)
  rw [eq_div_iff (by linarith : 1-d≠0)]
  linarith [(interior_root lo hi).mp r]

#print axioms two_roots
#print axioms zero_bias
#print axioms at_most_three
end
end DoubleSix.PassBlock
