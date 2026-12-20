import DoubleSix.StaticGreatest

/-! The centered cycle is always transient after the two owned prices
have been selected. This section works with arbitrary signed inputs. -/
namespace DoubleSix.PassBlock
noncomputable section
variable {s t : Data} (h : Transient s t) {x y u w : ℝ}
include h

theorem center_step :
    x ≤ max (s.c-s.p*max (t.c-t.p*x) w) u ↔ x ≤ center s t u w := by
  have f : Antitone (fun z => s.c-s.p*z) :=
    fun _ _ k => sub_le_sub_left (mul_le_mul_of_nonneg_left k h.left) _
  have a : s.c-s.p*max (t.c-t.p*x) w = min (s.c-s.p*(t.c-t.p*x)) (s.c-s.p*w) := f.map_max
  have c := comparisons (x:=x) (a:=s.c) (b:=t.c) h.small
  rw [a]
  simp only [center,le_max_iff,le_min_iff,c.1]

theorem center_equation :
    x = max (s.c-s.p*max (t.c-t.p*x) w) u ↔ x = center s t u w := by
  have f : Antitone (fun z => s.c-s.p*z) :=
    fun _ _ k => sub_le_sub_left (mul_le_mul_of_nonneg_left k h.left) _
  have a : s.c-s.p*max (t.c-t.p*x) w = min (s.c-s.p*(t.c-t.p*x)) (s.c-s.p*w) := f.map_max
  have c := comparisons (x:=x) (a:=s.c) (b:=t.c) h.small
  rw [a,le_antisymm_iff,le_antisymm_iff (a:=x) (b:=center s t u w)]
  simp only [center,max_le_iff,le_max_iff,min_le_iff,le_min_iff,c.1,c.2]

theorem center_fix (u w : ℝ) :
    center s t u w = max (s.c-s.p*center t s w u) u := by
  have e := (center_equation h (x:=center s t u w) (u:=u) (w:=w)).mpr rfl
  have r := middle h.turn (x:=max (t.c-t.p*center s t u w) w) rfl e
  exact e.trans (by rw [r])

theorem center_post (e : x ≤ max (s.c-s.p*y) u) (g : max (t.c-t.p*x) w ≤ y) :
    x ≤ center s t u w ∧ center t s w u ≤ y := by
  have a := (center_step h).mp (e.trans (max_le_max
    (sub_le_sub_left (mul_le_mul_of_nonneg_left g h.left) _) le_rfl))
  exact ⟨a,(center_fix h.turn w u).le.trans ((max_le_max
    (sub_le_sub_left (mul_le_mul_of_nonneg_left a h.right) _) le_rfl).trans g)⟩

#print axioms center_fix
#print axioms center_post
end
end DoubleSix.PassBlock
