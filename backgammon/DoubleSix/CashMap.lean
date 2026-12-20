import DoubleSix.CashEngine

/-! Relabel next-turn leaves while preserving the entire ordered tree.
This is stronger than preservation of its optimal price. -/
namespace DoubleSix.Cash.Shape
open Code
variable {S X : Type} (e : S → X)

def convert : Raw S → Raw X
| .next s => .next (e s)
| .pay a => .pay a
| .raise t => .raise (convert t)
| .fork p l r => .fork p (convert l) (convert r)
| .toss n l r => .toss n (convert l) (convert r)

noncomputable section
def project : Tree S → Tree X
| .next s => .next (e s)
| .pay a => .pay a
| .raise t => .raise (project t)
| .fork p l r => .fork p (project l) (project r)
| .toss w l r => .toss w (project l) (project r)

theorem compile (t : Raw S) : real (convert e t) = project e (real t) := by
  induction t with
  | pay _ | next _ => rfl
  | raise _ h => rw [convert,real,real,project,h]
  | fork _ _ _ l r | toss _ _ _ l r => simp only [convert,real,project,l,r]

theorem amount (i : Bool) (x : X → ℝ) (t : Tree S) :
    bell i x (project e t) = bell i (x ∘ e) t := by
  induction t with
  | pay _ | next _ => rfl
  | raise _ h => rw [project,bell,bell,h]
  | fork _ _ _ l r | toss _ _ _ l r => simp only [project,bell,l,r]

theorem charge (q : ℝ) (f : ℝ → ℝ) (x : X → ℝ) (t : Tree S) :
    worst q f x (project e t) = worst q f (x ∘ e) t := by
  induction t with
  | pay _ | next _ => rfl
  | raise _ h => rw [project,worst,worst,h]
  | fork _ _ _ l r | toss _ _ _ l r => simp only [project,worst,l,r]

theorem legal (t : Tree S) : valid (project e t) ↔ valid t := by
  induction t with
  | pay _ | next _ => rfl
  | raise _ h => exact h
  | fork _ _ _ l r | toss _ _ _ l r => simp only [project,valid,l,r]

theorem closed (i : Bool) (t : Tree S) : quiet i (project e t) ↔ quiet i t := by
  induction t with
  | pay _ | next _ | raise _ => rfl
  | fork _ _ _ l r | toss _ _ _ l r => simp only [project,quiet,l,r]

theorem gaps (i : Bool) (x v : X → ℝ) (t : Tree S) :
    preserves i x v (project e t) ↔ preserves i (x ∘ e) (v ∘ e) t := by
  induction t with
  | pay _ | next _ => rfl
  | raise _ h => exact h
  | fork _ _ _ l r | toss _ _ _ l r => simp only [project,preserves,amount,l,r]

structure Quotient (d : X → S) (G : Game S) (H : Game X) : Prop where
  section_eq : ∀ x, e (d x) = x
  link : ∀ s, project e (G s) = H (e s)

namespace Quotient
variable {e} {d : X → S} {G : Game S} {H : Game X} (h : Quotient e d G H)
include h

theorem at_rep (x : X) : project e (G (d x)) = H x := by rw [h.link,h.section_eq]

theorem step_eq (i : Bool) (y : X → ℝ) :
    step G i (y ∘ e) = (step H i y) ∘ e := by
  funext s
  rw [Function.comp_apply,step,step,← h.link,amount]

theorem ordinary_eq (i : Bool) (n : ℕ) :
    ordinary G i n = (ordinary H i n) ∘ e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold ordinary at *
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih,h.step_eq]

theorem survive_eq (n : ℕ) : survive G n = (survive H n) ∘ e := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold survive at *
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    funext s
    simp only [Function.comp_apply,← h.link,risk,charge]

theorem rules (ok : Rules G) : Rules H := by
  refine ⟨fun x => ?_,fun i x => ?_,fun B b x => ?_,?_⟩
  · rw [← h.at_rep,legal];exact ok.awards _
  · rw [← h.at_rep,closed];exact ok.closed _ _
  · rw [← h.at_rep,cash,charge];exact ok.budget B b _
  obtain ⟨n,r,b,t⟩ := ok.stops
  refine ⟨n,r,b,fun x => ?_⟩
  have p : survive G n (d x) ≤ r := t (d x)
  rw [h.survive_eq,Function.comp_apply,h.section_eq] at p
  exact p

#print axioms rules
end Quotient
end
end DoubleSix.Cash.Shape
