import DoubleSix.Full
import DoubleSix.History

/-! Implement a specified checker action by a binary-tree selector.
The opposing selector cannot change a turn controlled by the mover. -/
namespace DoubleSix.Realize
noncomputable section
open DoubleSix.Full DoubleSix.Arena

variable {X : Type}

def Contains (x : X) : Choice X → Prop
| .leaf y => y=x
| .low l r => Contains x l ∨ Contains x r
| .high l r => Contains x l ∨ Contains x r

open Classical in
def find (x : X) : Select X := fun l _ => decide (Contains x l)

def At (p : Bool) (x : X) (u v : Select X) := if p then v=find x else u=find x


theorem determine {p : Bool} {u v : Select X} {x a : X} {l : List X} (wanted : At p x u v)
    (mem : x ∈ a::l) : pick u v (tree p a l) = x := by
  classical
  induction l with
  | nil => simp [tree,pick] at *; exact mem.symm
  | cons z l ih =>
    cases p <;> simp only [At,if_true,Bool.false_eq_true,if_false] at wanted
    · subst u
      simp only [tree,Bool.false_eq_true,if_false,pick,find,Contains,decide_eq_true_eq]
      split
      · assumption
      rename_i e
      apply ih
      have ne : x ≠ z := fun h => e h.symm
      simpa [ne] using mem
    subst v
    simp only [tree,if_true,pick,find,Contains,decide_eq_true_eq]
    split
    · assumption
    rename_i e
    apply ih
    have ne : x ≠ z := fun h => e h.symm
    simpa [ne] using mem

theorem ignore {p : Bool} {u v w z : Select X} (eq : if p then v=z else u=w)
    (a : X) (l : List X) : pick u v (tree p a l) = pick w z (tree p a l) := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    cases p <;> simp only [if_true,Bool.false_eq_true,if_false] at eq ih <;>
      subst_vars <;> simp only [tree,if_true,Bool.false_eq_true,if_false,pick,ih]

variable {C : Type}

theorem realizes (r : Terms C) (s : State C) (d : Rules.Roll) (t : Plays s d)
    {u v : Select (Leaf (layout C) s d)} (wanted : At s.2.1 (next r s s.2.2 d t) u v) :
    pick u v (choices r s s.2.2 d) = next r s s.2.2 d t :=
  determine wanted (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨t,List.mem_attach _ _,rfl⟩))

#print axioms realizes
end
end DoubleSix.Realize
