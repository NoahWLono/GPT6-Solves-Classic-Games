import DoubleSix.CashOrder
import DoubleSix.CashLift
import DoubleSix.CashWhole

/-! Canonical turn trees are a quotient by permutations of the checker
lists. All dice and decisions remain in the same order. -/
namespace DoubleSix.Cash.Sorted
open DoubleSix.Unlimited DoubleSix.Full DoubleSix.Rules
open DoubleSix.Canonical (state position label)
open Code Shape

abbrev Key := {s : Node // state s = s}
def encode (s : Node) : Key := ⟨state s,Prod.ext (Canonical.idem _) rfl⟩
def decode (k : Key) := k.val

theorem restore (x : Key) : encode (decode x) = x := Subtype.ext x.property

theorem after_same (j : Bool) {a b : Position} (p : Bool) (c : Rights) (r : Roll)
    (m : Plays (a,p,c) r) (n : Plays (b,p,c) r) (h : label m.val = label n.val) :
    convert encode (after j (a,p,c) r m) = convert encode (after j (b,p,c) r n) := by
  have perm := Canonical.equal_board.mp (congrArg Prod.snd h :
    Canonical.board m.val.2 = Canonical.board n.val.2)
  by_cases endm : finished m.val.2.swap
  · have endn := perm.swap.live.mp endm
    simp only [after,dif_pos endm,dif_pos endn,unitRoll,factor_perm perm.2]
  have endn := mt perm.swap.live.mpr endm
  simp only [after,dif_neg endm,dif_neg endn,convert]
  exact congrArg Raw.next (Subtype.ext (Prod.ext (Canonical.key.mpr perm.swap) rfl))

theorem select_convert {U V : Type} (f : U → V)
    (p : Bool) (b : Raw U) (l : List (Raw U)) :
    convert f (select p b l) = select p (convert f b) (l.map (convert f)) := by
  induction l with
  | nil => rfl
  | cons t l ih => rw [select,convert,ih,List.map_cons,select]

theorem checker_same (j : Bool) {a b : Position} (h : Perm a.val b.val)
    (p : Bool) (c : Rights) (r : Roll) :
    convert encode (checker j (a,p,c) r) = convert encode (checker j (b,p,c) r) := by
  have eq := Canonical.ordered_moves h r.1 r.2
  have first : label (base (a,p,c) r).val = label (base (b,p,c) r).val := by
    unfold base
    exact Canonical.same_head eq _ _
  rw [checker,checker,select_convert,select_convert,List.map_map,List.map_map,
    after_same j p c r _ _ first]
  exact congrArg (select p _) (Canonical.same_map eq _ _ (after_same j p c r))

theorem dice_convert {U V X : Type} (f : U → V)
    (m n : X → Raw U) (h : ∀ r, convert f (m r) = convert f (n r))
    (l : List X) : convert f (dice m l) = convert f (dice n l) := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    cases l with
    | nil => exact h r
    | cons s ss => rw [dice,dice,convert,convert,h,ih]

theorem roll_same (j : Bool) {a b : Position} (h : Perm a.val b.val)
    (p : Bool) (c : Rights) :
    convert encode (roll j (a,p,c)) = convert encode (roll j (b,p,c)) :=
  dice_convert _ _ _ (checker_same j h p c) _

theorem turn_same (j : Bool) (s : Node) :
    convert encode (Code.compile j s) = convert encode (Code.compile j (state s)) := by
  rcases s with ⟨a,p,c⟩
  have h : Perm a.val (position a).val := (Canonical.perm a.val).symm
  by_cases u : mayOffer (a,p,c)
  · have v : mayOffer (position a,p,c) := u
    simp only [state,Code.compile,if_pos u,if_pos v,offer,convert,afterTake,roll_same j h]
  have v : ¬mayOffer (position a,p,c) := u
  simp only [state,Code.compile,if_neg u,if_neg v,roll_same j h]

def turn (j : Bool) (x : Key) := convert encode (Code.compile j (decode x))
noncomputable def game (j : Bool) : Game Key := fun x => real (turn j x)

theorem link (j : Bool) : Shape.Quotient encode decode (Board.table j) (game j) := by
  refine ⟨restore,fun s => ?_⟩
  rw [← compile_eq,← Shape.compile,turn_same]
  rfl

#print axioms link
end DoubleSix.Cash.Sorted
