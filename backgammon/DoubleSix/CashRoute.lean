import DoubleSix.CashCode

/-! A concrete trace returned by a menu traversal follows successive
deterministic choices of the proved controller. Every internal node
belongs to the player, with unchanged memory. -/
namespace DoubleSix.Cash.Code
open Job
variable {S X : Type} {i : Bool} {σ : Actor S Mode}

inductive Route (i : Bool) (σ : Actor S Mode) (c : Mode) : Tree S → Tree S → Prop
| stop (t) : Route i σ c t t
| left {l r t} (pick : σ.pick c (.fork i l r) = Prob.left)
    (mem : σ.update c (.fork i l r) true = c)
    (tail : Route i σ c l t) : Route i σ c (.fork i l r) t
| right {l r t} (pick : σ.pick c (.fork i l r) = Prob.right)
    (mem : σ.update c (.fork i l r) false = c)
    (tail : Route i σ c r t) : Route i σ c (.fork i l r) t

theorem different : Prob.left ≠ Prob.right := fun h =>
  one_ne_zero (congrArg Prob.w h)

theorem Route.optimal {G : Game S} {a : S → ℝ} (w : Witness G i a) {t u : Tree S}
    (h : Route i w.actor none t u) (sep : preserves i a w.v t) :
    bell i a u = bell i a t := by
  induction h with
  | stop _ => rfl
  | @left l r _ p _ _ ih =>
    simp only [Witness.actor,Witness.play,pick] at p
    rw [bell,if_pos rfl,ih sep.2.2.1]
    split at p
    next y => exact (max_eq_left (same_choice w.lower sep.1 y)).symm
    exact (different p.symm).elim
  | @right l r _ p _ _ ih =>
    simp only [Witness.actor,Witness.play,pick] at p
    rw [bell,if_pos rfl,ih sep.2.2.2]
    split at p
    · exact (different p).elim
    next n => exact (max_eq_right (same_choice w.lower sep.2.1 (le_of_not_ge n))).symm

namespace Job.Plan
variable (P : Plan S) (c : Mode)

def leaf (f : X → Raw S) (b : X) : List X → X
| [] => b
| x::xs =>
  let t := Raw.fork P.side (f x) (select P.side (f b) (xs.map f))
  if P.choose c t then x else leaf f b xs

theorem unchanged (l r : Raw S) (bit : Bool) :
    P.update c (.fork P.side l r) bit = c := by
  cases c <;> simp [update]

theorem route (moves : ∀ t bit, pureBit (P.choose c t) = σ.pick c (real t) ∧
    P.update c t bit = σ.update c (real t) bit)
    (f : X → Raw S) (b : X) (xs : List X) :
    Route P.side σ c (real (select P.side (f b) (xs.map f)))
      (real (f (P.leaf c f b xs))) := by
  induction xs with
  | nil => exact .stop _
  | cons x xs ih =>
    let t := Raw.fork P.side (f x) (select P.side (f b) (xs.map f))
    have mem (d : Bool) : σ.update c (real t) d = c :=
      (moves t d).2.symm.trans (P.unchanged _ _ _ _)
    have eq := (moves t true).1.symm
    simp only [List.map_cons,select,real,leaf]
    split
    next e =>
      have y : P.choose c t = true := e
      rw [y] at eq
      exact .left eq (mem _) (.stop _)
    next e =>
      have n : P.choose c t = false := Bool.eq_false_iff.mpr e
      rw [n] at eq
      exact .right eq (mem _) ih

end Job.Plan
#print axioms Route.optimal
#print axioms Job.Plan.route
end DoubleSix.Cash.Code
