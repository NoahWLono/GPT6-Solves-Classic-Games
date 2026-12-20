import DoubleSix.CashEntryBounds

/-! Every observed die pair is a subtree of a mandatory roll. The
opening is a uniform choice of 30 such subtrees with no initial offer.
The same two controllers work with their memories freshly initialized
at each of these phases. -/
namespace DoubleSix.Cash
noncomputable section
variable {S X : Type} {i : Bool} {a v : S → ℝ}

theorem preserves_draw (f : X → Tree S) (rs : List X) :
    preserves i a v (lottery f rs) ↔ ∀ r ∈ rs, preserves i a v (f r) := by
  induction rs with
  | nil => simp [lottery,preserves]
  | cons r rs ih =>
    cases rs with
    | nil => simp [lottery]
    | cons u us =>
      change (preserves i a v (f r) ∧ preserves i a v (lottery f (u::us))) ↔ _
      simp only [ih,List.forall_mem_cons]

namespace Board
open DoubleSix.Full DoubleSix.Unlimited
open DoubleSix.Rules (Roll)
open DoubleSix.Bear (rolls)

def firstBoard (r : Roll) : Node := (Full.initial,decide (r.1 < r.2),none)
def firstRoll (j : Bool) := fun r => checkers j (firstBoard r) r
def fresh (j : Bool) := lottery (firstRoll j) Cube.opening

theorem conditional (j : Bool) (i : Bool) (x : Node → ℝ) :
    bell i x (fresh j) = (Cube.opening.map fun r => bell i x (firstRoll j r)).sum/30 := by
  have ne : Cube.opening ≠ [] := by decide
  rw [fresh,mean _ (bell i x) (fun _ _ _ => rfl) _ ne,Cube.opening_mass.2.1]
  norm_num

theorem opening_ordinary : ∀ r ∈ Cube.opening, r ∈ rolls := by decide +kernel

inductive Phase (j : Bool) : Tree Node → Prop
| pre (s : Node) : Phase j (table j s)
| rolling (s : Node) : Phase j (roll j s)
| played (s : Node) (r : Roll) (ok : r ∈ rolls) : Phase j (checkers j s r)
| offered (s : Node) (ok : mayOffer s) : Phase j (response j s)
| post (s : Node) (ok : mayOffer s) : Phase j (.raise (roll j (afterTake s)))
| opening : Phase j (fresh j)
| terminal (x : ℝ) : Phase j (.pay x)
| pending {p l r} (h : Phase j (.fork p l r)) : Phase j l
| alternative {p l r} (h : Phase j (.fork p l r)) : Phase j r

variable {j : Bool} {x : Node → ℝ}

theorem prepare (w : Witness (table j) i x) (s : Node) :
    preserves i x w.v (roll j s) := by
  have h := w.apart s
  rw [table] at h
  split at h
  · exact h.2.2.1
  exact h

theorem ready (w : Witness (table j) i x) {t : Tree Node} (h : Phase j t) :
    preserves i x w.v t := by
  induction h with
  | pre s => exact w.apart s
  | rolling s => exact prepare w s
  | played s r hr =>
    exact (preserves_draw _ _).mp (prepare w s) r hr
  | offered s ok =>
    have m := w.apart s
    rw [table,if_pos ok] at m
    exact m.2.2.2
  | post s _ => exact prepare w (afterTake s)
  | opening =>
    apply (preserves_draw _ _).mpr
    intro r hr
    exact (preserves_draw _ _).mp (prepare w (firstBoard r)) r (opening_ordinary r hr)
  | terminal _ => exact trivial
  | pending _ h => exact h.2.2.1
  | alternative _ h => exact h.2.2.2

#print axioms conditional
#print axioms ready
end Board
end
end DoubleSix.Cash
