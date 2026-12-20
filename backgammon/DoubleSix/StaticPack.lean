import DoubleSix.StaticCenter

/-! The block operator uses six oriented quantities. An increase in
permanent player 0 signs decreases the three player 1 coordinates. -/
namespace DoubleSix.PassBlock
noncomputable section

@[ext] structure Pack where
  x : ℝ
  y : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

structure Below (u v : Pack) : Prop where
  x : u.x ≤ v.x
  y : v.y ≤ u.y
  a : u.a ≤ v.a
  b : v.b ≤ u.b
  c : u.c ≤ v.c
  d : v.d ≤ u.d

structure Increase (s r : Data) : Prop where
  p : s.p = r.p
  m : s.m ≤ r.m
  n : s.n ≤ r.n
  c : s.c ≤ r.c

theorem Below.refl (u : Pack) : Below u u := ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩
theorem Increase.refl (s : Data) : Increase s s := ⟨rfl,le_rfl,le_rfl,le_rfl⟩

def update (s t : Data) (u : Pack) : Pack :=
  ⟨max (s.n-s.p*u.b) (quote s u.y),max (t.n-t.p*u.a) (quote t u.x),
    other s u.y,other t u.x,
    max (s.c-s.p*u.d) (quote s u.y),max (t.c-t.p*u.c) (quote t u.x)⟩

def answer (s t : Data) : Pack :=
  let X := high s t
  let Y := low s t
  let e := quote s Y
  let f := quote t X
  ⟨X,Y,other s Y,other t X,center s t e f,center t s f e⟩

variable {s t r q : Data} {u v : Pack}

theorem updated (h : Transient s t) : answer s t = update s t (answer s t) := by
  have w := solution h
  exact Pack.ext w.first w.second rfl rfl (center_fix h _ _) (center_fix h.turn _ _)

theorem less_other {x y : ℝ} (a : Increase s r) (pos : 0 ≤ s.p) (k : y ≤ x) :
    other s x ≤ other r y := by
  unfold other
  rw [← a.p]
  exact sub_le_sub a.m (mul_le_mul_of_nonneg_left k pos)

theorem less_quote {x y : ℝ} (a : Increase s r) (pos : 0 ≤ s.p) (k : y ≤ x) :
    quote s x ≤ quote r y :=
  min_le_min le_rfl (mul_le_mul_of_nonneg_left (less_other a pos k) (by norm_num))

theorem update_mono (h : Transient s t) (l : Increase s r) (k : Increase q t)
    (a : Below u v) : Below (update s t u) (update r q v) := by
  have p : 0 ≤ q.p := k.p.symm ▸ h.right
  have left := less_quote l h.left a.y
  have right := less_quote k p a.x
  refine ⟨max_le_max ?_ left,max_le_max ?_ right,less_other l h.left a.y,
    less_other k p a.x,max_le_max ?_ left,max_le_max ?_ right⟩
  · rw [← l.p];exact sub_le_sub l.n (mul_le_mul_of_nonneg_left a.b h.left)
  · rw [k.p];exact sub_le_sub k.n (mul_le_mul_of_nonneg_left a.a h.right)
  · rw [← l.p];exact sub_le_sub l.c (mul_le_mul_of_nonneg_left a.d h.left)
  rw [k.p];exact sub_le_sub k.c (mul_le_mul_of_nonneg_left a.c h.right)

#print axioms updated
#print axioms update_mono
end
end DoubleSix.PassBlock
