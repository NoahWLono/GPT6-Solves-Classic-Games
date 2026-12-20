import DoubleSix.Transport
import DoubleSix.Segment

/-! A finite label identifies regions on which a finite expression
made from linear operations and min/max commutes with every convex combination.
No enumeration of labels or restriction on the domain is needed. -/
namespace DoubleSix.Cell
open DoubleSix.Segment DoubleSix.Full DoubleSix.Arena DoubleSix.Rules
noncomputable section

variable {X Y Z : Type}

def Pieces (m : ℝ → X → X → X) (f : X → ℝ) : Prop :=
  ∃ I : Type, Finite I ∧ ∃ tag : X → I,
    ∀ a b, tag a = tag b → ∀ t, 0 ≤ t → t ≤ 1 → f (m t a b) = mix t (f a) (f b)

variable {m : ℝ → X → X → X} {f g : X → ℝ}

theorem single (h : ∀ a b t, 0 ≤ t → t ≤ 1 → f (m t a b) = mix t (f a) (f b)) : Pieces m f :=
  ⟨Unit,inferInstance,fun _ => (),fun a b _ => h a b⟩

theorem Pieces.add (u : Pieces m f) (v : Pieces m g) :
    Pieces m (fun a => f a + g a) := by
  obtain ⟨I,fi,t,l⟩ := u
  obtain ⟨J,fj,q,r⟩ := v
  refine ⟨I × J,inferInstance,fun a => (t a,q a),?_⟩
  intro a b e z p h
  dsimp only
  rw [l a b (congrArg Prod.fst e) z p h,r a b (congrArg Prod.snd e) z p h]
  unfold mix
  ring

theorem Pieces.div (u : Pieces m f) (d : ℝ) : Pieces m (fun a => f a / d) := by
  obtain ⟨I,fi,t,l⟩ := u
  refine ⟨I,fi,t,fun a b e z p h => ?_⟩
  dsimp only
  rw [l a b e z p h]
  unfold mix
  ring

theorem Pieces.pick (u : Pieces m f) (v : Pieces m g) (j : Bool) :
    Pieces m (fun a => if j then min (f a) (g a) else max (f a) (g a)) := by
  obtain ⟨I,fi,t,l⟩ := u
  obtain ⟨J,fj,q,r⟩ := v
  refine ⟨I × J × Bool,inferInstance,fun a => (t a,q a,decide (f a ≤ g a)),?_⟩
  intro a b e z p h
  simp only [Prod.mk.injEq,decide_eq_decide] at e
  dsimp only
  rw [l a b e.1 z p h,r a b e.2.1 z p h]
  have safe : Align (f a) (g a) (f b) (g b) := by
    rcases le_or_gt (f a) (g a) with k|k
    · exact Or.inl ⟨k,e.2.2.mp k⟩
    exact Or.inr ⟨k.le,le_of_not_ge (mt e.2.2.mpr (not_le_of_gt k))⟩
  cases j
  · exact mix_max p h safe
  exact mix_min p h safe

theorem Pieces.min (u : Pieces m f) (v : Pieces m g) :
    Pieces m (fun a => min (f a) (g a)) := u.pick v true
theorem Pieces.max (u : Pieces m f) (v : Pieces m g) :
    Pieces m (fun a => max (f a) (g a)) := u.pick v false

theorem sum (l : List Y) (u : X → Y → ℝ) (h : ∀ y, Pieces m (fun a => u a y)) :
    Pieces m (fun a => (l.map (u a)).sum) := by
  induction l with
  | nil => exact single (by simp [mix])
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
      ∀ z, 0 ≤ z → z ≤ 1 → ∀ y, u (m z a b) y = mix z (u a y) (u b y) := by
  classical
  unfold Pieces at h
  choose I fi rest using h
  choose t e using rest
  haveI : ∀ y, Finite (I y) := fi
  exact ⟨∀ y, I y,inferInstance,fun a y => t y a,fun a b eq z p l y => e y a b (congrFun eq y) z p l⟩

#print axioms Pieces.pick
#print axioms together
end
end DoubleSix.Cell
