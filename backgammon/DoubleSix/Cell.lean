import DoubleSix.Transport

/-! A finite label identifies regions on which a finite expression
made from linear operations and min/max commutes with midpoints.
No enumeration of labels or restriction on the domain is needed. -/
namespace DoubleSix.Cell
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules
noncomputable section

variable {X Y Z : Type}

def Pieces (m : X → X → X) (f : X → ℝ) : Prop :=
  ∃ I : Type, Finite I ∧ ∃ tag : X → I,
    ∀ a b, tag a = tag b → f (m a b) = (f a + f b) / 2

variable {m : X → X → X} {f g : X → ℝ}

theorem single (h : ∀ a b, f (m a b) = (f a + f b) / 2) : Pieces m f :=
  ⟨Unit,inferInstance,fun _ => (),fun a b _ => h a b⟩

theorem Pieces.add (u : Pieces m f) (v : Pieces m g) :
    Pieces m (fun a => f a + g a) := by
  obtain ⟨I,fi,t,l⟩ := u
  obtain ⟨J,fj,q,r⟩ := v
  refine ⟨I × J,inferInstance,fun a => (t a,q a),?_⟩
  intro a b e
  dsimp only
  rw [l a b (congrArg Prod.fst e),r a b (congrArg Prod.snd e)]
  ring

theorem Pieces.div (u : Pieces m f) (d : ℝ) : Pieces m (fun a => f a / d) := by
  obtain ⟨I,fi,t,l⟩ := u
  refine ⟨I,fi,t,fun a b e => ?_⟩
  dsimp only
  rw [l a b e]
  ring

theorem Pieces.pick (u : Pieces m f) (v : Pieces m g) (j : Bool) :
    Pieces m (fun a => if j then min (f a) (g a) else max (f a) (g a)) := by
  obtain ⟨I,fi,t,l⟩ := u
  obtain ⟨J,fj,q,r⟩ := v
  refine ⟨I × J × Bool,inferInstance,fun a => (t a,q a,decide (f a ≤ g a)),?_⟩
  intro a b e
  simp only [Prod.mk.injEq,decide_eq_decide] at e
  dsimp only
  rw [l a b e.1,r a b e.2.1]
  by_cases h : f a ≤ g a
  · have k := e.2.2.mp h
    have w := div_le_div_of_nonneg_right (add_le_add h k) (by norm_num : (0:ℝ) ≤ 2)
    cases j <;> simp only [if_false,if_true,Bool.false_eq_true,min_eq_left h,min_eq_left k,
      min_eq_left w,max_eq_right h,max_eq_right k,max_eq_right w]
  have ha := le_of_not_ge h
  have hb := le_of_not_ge (mt e.2.2.mpr h)
  have w := div_le_div_of_nonneg_right (add_le_add ha hb) (by norm_num : (0:ℝ) ≤ 2)
  cases j <;> simp only [if_false,if_true,Bool.false_eq_true,min_eq_right ha,min_eq_right hb,
    min_eq_right w,max_eq_left ha,max_eq_left hb,max_eq_left w]

theorem Pieces.min (u : Pieces m f) (v : Pieces m g) :
    Pieces m (fun a => min (f a) (g a)) := u.pick v true
theorem Pieces.max (u : Pieces m f) (v : Pieces m g) :
    Pieces m (fun a => max (f a) (g a)) := u.pick v false

theorem sum (l : List Y) (u : X → Y → ℝ) (h : ∀ y, Pieces m (fun a => u a y)) :
    Pieces m (fun a => (l.map (u a)).sum) := by
  induction l with
  | nil => exact single (by simp)
  | cons y l ih => exact (h y).add ih

theorem trees (j : Bool) (z : Y) (l : List Y) (u : X → Z → ℝ) (v : X → Y → Z)
    (h : ∀ y, Pieces m (fun a => u a (v a y))) :
    Pieces m (fun a => fold (u a) (tree j (v a z) (l.map (v a)))) := by
  induction l with
  | nil => exact h z
  | cons y l ih =>
    cases j <;> simp only [List.map_cons,tree,if_true,if_false,Bool.false_eq_true,fold]
    · exact (h y).max ih
    exact (h y).min ih

theorem together [Finite Y] (u : X → Y → ℝ) (h : ∀ y, Pieces m (fun a => u a y)) :
    ∃ I : Type, Finite I ∧ ∃ tag : X → I, ∀ a b, tag a = tag b →
      ∀ y, u (m a b) y = (u a y + u b y) / 2 := by
  classical
  unfold Pieces at h
  choose I fi rest using h
  choose t e using rest
  haveI : ∀ y, Finite (I y) := fi
  exact ⟨∀ y, I y,inferInstance,fun a y => t y a,fun a b eq y => e y a b (congrFun eq y)⟩

#print axioms Pieces.pick
#print axioms together
end
end DoubleSix.Cell
