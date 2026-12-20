import DoubleSix.InfShadow
import DoubleSix.Transport

/-! Transfer a game with finite context and fixed cube rights.
Changing the win and pass prices changes every solved board price
in the same way, including for cyclic checker play. -/
namespace DoubleSix.Inf
noncomputable section
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules
open DoubleSix.Bear (rolls)
open Filter

variable {p : Shift} {C : Type}

structure Moves (p : Shift) (r : Terms C) (v : ℕ → Terms C) : Prop where
  offer : ∀ i j c, (v i).canOffer j c = r.canOffer j c
  take : ∀ i j c, (v i).accepted j c = r.accepted j c
  pass : ∀ j c, p.Shows (r.pass j c) (fun i => (v i).pass j c)
  win : ∀ j c l, p.Shows (r.win j c l) (fun i => (v i).win j c l)

theorem tree_shift {X Y : Type} (j : Bool) (z : X) (l : List X)
    (f : Y → ℝ) (g : ℕ → Y → ℝ) (a : X → Y) (b : ℕ → X → Y)
    (h : ∀ t, p.Shows (f (a t)) (fun i => g i (b i t))) :
    p.Shows (fold f (tree j (a z) (l.map a)))
      (fun i => fold (g i) (tree j (b i z) (l.map (b i)))) := by
  induction l with
  | nil => exact h _
  | cons t ts ih =>
    cases j <;> simp only [List.map_cons,tree,if_true,if_false,Bool.false_eq_true,fold]
    · exact (h t).max ih
    exact (h t).min ih

namespace Moves
variable {r : Terms C} {v : ℕ → Terms C}
  {x : State C → ℝ} {y : ℕ → State C → ℝ}

def Paired (p : Shift) (x : State C → ℝ) (y : ℕ → State C → ℝ) :=
  ∀ s, p.Shows (x s) (fun i => y i s)

theorem played (m : Moves p r v) (h : Paired p x y)
    (s : State C) (c : C) (d : Roll) (t : Plays s d) :
    p.Shows (pay _ x (next r s c d t)) (fun i => pay _ (y i) (next (v i) s c d t)) := by
  by_cases e : finished t.val.2.swap
  · simp only [next,dif_pos e,pay,Sum.elim_inl,id]
    exact m.win _ _ _
  simp only [next,dif_neg e,pay,Sum.elim_inr]
  exact h _

theorem checker (m : Moves p r v) (h : Paired p x y)
    (s : State C) (c : C) (d : Roll) :
    p.Shows (fold (pay _ x) (choices r s c d))
      (fun i => fold (pay _ (y i)) (choices (v i) s c d)) :=
  tree_shift s.2.1 (base s d) (moves s.1.val d.1 d.2).attach
    (pay _ x) (fun i => pay _ (y i)) (next r s c d) (fun i => next (v i) s c d)
    (m.played h s c d)

theorem roll (m : Moves p r v) (h : Paired p x y) (b : Position) (j : Bool) (c : C) :
    p.Shows (Transport.roll r x b j c) (fun i => Transport.roll (v i) (y i) b j c) := by
  have den : p.Shows 36 (fun _ => 36) := by simpa using p.natural 36
  exact (Shift.sum rolls (fun d => fold (pay _ x) (choices r (b,j,c) c d))
    (fun i d => fold (pay _ (y i)) (choices (v i) (b,j,c) c d))
    (m.checker h (b,j,c) c)).div den

theorem update (m : Moves p r v) (h : Paired p x y) (s : State C) :
    p.Shows (T _ (game r) x s) (fun i => T _ (game (v i)) (y i) s) := by
  obtain ⟨b,j,c⟩ := s
  simp only [Transport.formula,m.offer,m.take]
  by_cases e : r.canOffer j c=true
  · simp only [if_pos e]
    cases j <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact (m.roll h _ _ _).max ((m.pass _ _).min (m.roll h _ _ _))
    exact (m.roll h _ _ _).min ((m.pass _ _).max (m.roll h _ _ _))
  simp only [if_neg e]
  exact m.roll h _ _ _

theorem solution [Fintype C] (m : Moves p r v) :
    Paired p (value _ (game r)) (fun i => value _ (game (v i))) := by
  let a := value _ (game r)
  let b := fun i s => p.atStep (a s) i
  have link : Paired p a b := fun s => p.itself _
  have each (s : State C) : ∀ᶠ i in hyperfilter ℕ, T _ (game (v i)) (b i) s = b i s := by
    have u := m.update link s
    rw [show T _ (game r) a = a from equation _ _] at u
    exact u.eq (link s)
  have good : ∀ᶠ i in hyperfilter ℕ, ∀ s, T _ (game (v i)) (b i) s = b i s :=
    eventually_all.mpr each
  intro s
  apply (link s).congr
  filter_upwards [good] with i eq
  exact congrFun ((Arena.unique _ (game (v i))).unique (funext eq) (equation _ _)) s

theorem opening {k : ℕ} {r : Terms (Capped k)} {v : ℕ → Terms (Capped k)}
    (m : Moves p r v) :
    p.Shows (openingValue r) (fun i => openingValue (v i)) := by
  have den : p.Shows 30 (fun _ => 30) := by simpa using p.natural 30
  exact (Shift.sum Cube.opening (first r) (fun i => first (v i))
    (fun d => m.checker m.solution (initial,decide (d.1<d.2),none) none d)).div den

#print axioms solution
#print axioms opening
end Moves
end
end DoubleSix.Inf
