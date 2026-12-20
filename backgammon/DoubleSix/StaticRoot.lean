import DoubleSix.StaticClip

/-! Fixed points of a clipped affine function, including the unit-slope
and expansive cases. No tolerance or iteration count enters the choice. -/
namespace DoubleSix.PassBlock
noncomputable section

def peak (a b c t : ℝ) :=
  if t < 1 then clip a b (c/(1-t))
  else if b ≤ c+t*b then b else a

variable {a b c t x : ℝ}

theorem before (s : t < 1) :
    x ≤ clip a b (c+t*x) ↔ x ≤ clip a b (c/(1-t)) := by
  have g : x ≤ c+t*x ↔ x ≤ c/(1-t) := by
    rw [le_div_iff₀ (by linarith : 0 < 1-t)]
    constructor <;> intro h <;> linarith
  simp only [clip,le_max_iff,le_min_iff,g]

theorem past (s : t < 1) :
    clip a b (c+t*x) ≤ x ↔ clip a b (c/(1-t)) ≤ x := by
  have g : c+t*x ≤ x ↔ c/(1-t) ≤ x := by
    rw [div_le_iff₀ (by linarith : 0 < 1-t)]
    constructor <;> intro h <;> linarith
  simp only [clip,max_le_iff,min_le_iff,g]

theorem subcritical (s : t < 1) :
    x = clip a b (c+t*x) ↔ x = clip a b (c/(1-t)) := by
  rw [le_antisymm_iff,le_antisymm_iff (a:=x) (b:=clip a b (c/(1-t))),before s,past s]

theorem greatest (h : a ≤ b) (c : ℝ) :
    IsGreatest {x : ℝ | x ≤ clip a b (c+t*x)} (peak a b c t) := by
  unfold peak
  split
  next s =>
    exact ⟨(before s).mpr le_rfl,fun _ q => (before s).mp q⟩
  next s =>
    have t1 := le_of_not_gt s
    split
    next up =>
      exact ⟨le_max_of_le_right (le_min le_rfl up),fun z q =>
        le_trans (show z ≤ clip a b (c+t*z) from q) (clip_mem h _).2⟩
    next down =>
      refine ⟨(clip_mem h (c+t*a)).1,?_⟩
      intro z q
      change z ≤ max a (min b (c+t*z)) at q
      rcases le_max_iff.mp q with le|le
      · exact le
      obtain ⟨l,r⟩ := le_min_iff.mp le
      exact (down (by nlinarith [mul_nonneg (sub_nonneg.mpr t1) (sub_nonneg.mpr l)])).elim

theorem peak_fix (h : a ≤ b) (pos : 0 ≤ t) (c : ℝ) :
    peak a b c t = clip a b (c+t*peak a b c t) := by
  have g := greatest (t:=t) h c
  exact le_antisymm g.1 (g.2 (clip_mono _ _ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left g.1 pos))))

theorem peak_top (h : a ≤ b) (eq : x = clip a b (c+t*x)) :
    x ≤ peak a b c t := (greatest (t:=t) h c).2 eq.le

#print axioms subcritical
#print axioms peak_fix
#print axioms peak_top
end
end DoubleSix.PassBlock
