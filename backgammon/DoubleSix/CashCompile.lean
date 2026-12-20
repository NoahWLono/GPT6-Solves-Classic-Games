import DoubleSix.CashRaw
import DoubleSix.CashOpening

/-! Rational turn instructions compile to precisely the same trees as
the full standard security problem. The proof preserves the order and
identity of action branches, including ties. -/
namespace DoubleSix.Cash.Code
open DoubleSix.Unlimited DoubleSix.Full DoubleSix.Rules
open DoubleSix.Executable (terms)
open DoubleSix.Bear (rolls)
variable {S X Y : Type}

def select (p : Bool) (b : Raw S) : List (Raw S) → Raw S
| [] => b
| h::t => .fork p h (select p b t)

theorem real_select (p : Bool) (f : X → Raw S) (g : X → Y)
    (u : Y → Tree S) (eq : ∀ t, real (f t) = u (g t))
    (b : X) (l : List X) :
    real (select p (f b) (l.map f)) = branches u (tree p (g b) (l.map g)) := by
  induction l with
  | nil => exact eq b
  | cons _ _ ih => cases p <;> simp [select,tree,real,branches,eq,ih]

variable (j : Bool) (s : Node)

def after (r : Roll) (m : Plays s r) : Raw Node :=
  if h : finished m.val.2.swap then .pay ((unitRoll j).win s.2.1 s.2.2 m.val.2.2)
  else
    let v := turn_valid s.1.property.1 m.property
    let u := turn_unlocked m.property s.1.property.2.1
    .next (⟨m.val.2.swap,valid_swap v,u,h⟩,!s.2.1,s.2.2)

theorem after_eq (r : Roll) (m : Plays s r) :
    real (after j s r m) =
      Board.finish (Full.next (terms (unitRoll j)) s s.2.2 r m) := by
  by_cases h : finished m.val.2.swap <;>
    simp [after,Full.next,h,real,Board.finish,terms]

def checker (r : Roll) : Raw Node :=
  select s.2.1 (after j s r (base s r))
    ((moves s.1.val r.1 r.2).attach.map (after j s r))

theorem checker_eq (r : Roll) :
    real (checker j s r) = Board.checkers j s r :=
  real_select s.2.1 (after j s r) (Full.next (terms (unitRoll j)) s s.2.2 r)
    Board.finish (after_eq j s r) (base s r) _

def roll := dice (checker j s) rolls

theorem roll_eq : real (roll j s) = Board.roll j s :=
  dice_eq _ _ (checker_eq j s) _

def offer := Raw.fork (!s.2.1) (.pay (if s.2.1 then -1 else 1))
   (.raise (roll j (afterTake s)))

theorem offer_eq : real (offer j s) = Board.response j s := by
  simp [offer,Board.response,real,roll_eq,signed,apply_ite]

def compile :=
  if mayOffer s then .fork s.2.1 (roll j s) (offer j s) else roll j s

theorem compile_eq : real (compile j s) = Board.table j s := by
  by_cases h : mayOffer s <;> simp [compile,Board.table,h,real,roll_eq,offer_eq]

def opening := dice (fun r => checker j (Board.firstBoard r) r) Cube.opening

theorem opening_eq : real (opening j) = Board.fresh j :=
  dice_eq _ _ (fun r => checker_eq j _ r) _

#print axioms compile_eq
#print axioms opening_eq
end DoubleSix.Cash.Code
