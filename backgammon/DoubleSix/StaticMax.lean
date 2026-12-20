import DoubleSix.StaticPack

/-! Any simultaneous lower inequalities at the six prices are bounded
by the selected solution. In particular this proves monotonicity in all
moving-roll inputs, even at jumps between roots. -/
namespace DoubleSix.PassBlock
noncomputable section
variable {s t r q : Data} {u : Pack} {x y : ℝ}

theorem row_bounds (h : Transient s t) :
    (x ≤ price s t x y ↔ x ≤ response s t y) ∧
    (price s t x y ≤ x ↔ response s t y ≤ x) := by
  have c := comparisons (x:=x) (a:=s.n) (b:=t.m) h.small
  simp only [price,response,row_eq,wait,other,quote,base,le_max_iff,max_le_iff,c.1,c.2,true_and]

theorem owned_post (h : Transient s t) (e : x ≤ price s t x y) (f : price t s y x ≤ y) :
    x ≤ high s t ∧ low s t ≤ y := by
  have a := (row_bounds h).1.mp e
  have d := (row_bounds h.turn).2.mp f
  have g : x ≤ response s t (response t s x) := a.trans (antitone _ _ h.left d)
  rw [composite h] at g
  have z : x ≤ high s t := (greatest (t:=slope s t) (ordered h) (bias s t)).2 g
  exact ⟨z,(antitone _ _ h.right z).trans d⟩

theorem maximal (h : Transient s t) (e : Below u (update s t u)) :
    Below u (answer s t) := by
  have a : u.a ≤ other s u.y := e.a
  have b : other t u.x ≤ u.b := e.b
  have i : u.x ≤ price s t u.x u.y := e.x.trans
    (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left b h.left) _) le_rfl)
  have k : price t s u.y u.x ≤ u.y :=
    (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left a h.right) _) le_rfl).trans e.y
  obtain ⟨x,y⟩ := owned_post h i k
  have z : u.c ≤ max (s.c-s.p*u.d) (quote s (low s t)) :=
    e.c.trans (max_le_max le_rfl (less_quote (.refl _) h.left y))
  have w : max (t.c-t.p*u.c) (quote t (high s t)) ≤ u.d :=
    (max_le_max le_rfl (less_quote (.refl _) h.right x)).trans e.d
  have m := center_post h z w
  exact ⟨x,y,a.trans (less_other (.refl _) h.left y), (less_other (.refl _) h.right x).trans b,
    m.1,m.2⟩

theorem answer_mono (h : Transient s t) (g : Transient r q)
    (a : Increase s r) (b : Increase q t) :
    Below (answer s t) (answer r q) := by
  apply maximal g
  exact (congrArg (fun z => Below z (update r q (answer s t))) (updated h)).mpr
    (update_mono h a b (.refl _))

#print axioms maximal
#print axioms answer_mono
end
end DoubleSix.PassBlock
