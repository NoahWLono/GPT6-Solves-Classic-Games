import DoubleSix.CenterLimits
import DoubleSix.CapUnique

/-! Joint solutions restricted to a single right. Ordinary scoring gives
the same checker game at all three rights. Jacoby uses a different one
before the first acceptance. -/
namespace DoubleSix.Center
open Arena Full Transport Unlimited
noncomputable section

def sectionAt (x : Node → ℝ) (c : Rights) (s : State) := x (s.1,s.2.1,c)
def taker (x : Node → ℝ) (s : State) := x (owned s)
def jac (j : Bool) (c : Rights) := j && c.isNone

theorem section_roll (j : Bool) (x : Node → ℝ) (c : Rights) (s : State) :
    R j x (s.1,s.2.1,c) = wait (jac j c) (sectionAt x c) s := by
  have e := scaled (Executable.terms (unitRoll j)) (terms (jac j c)) x (sectionAt x c)
    s.1 s.2.1 c () (by norm_num : (0:ℝ) ≤ 1)
    (fun l => by
      cases p : s.2.1 <;> cases c <;> cases j <;>
        simp [terms,jac,Full.money,layer,decode,Executable.terms,unitRoll,Cube.factor,
          Cube.center,Cube.stake] <;> split_ifs <;> norm_num)
    (fun _ _ => (one_mul _).symm)
  rw [one_mul] at e
  exact e

theorem first_price {j : Bool} {x : Node → ℝ} (h : F j x = x) :
    sectionAt x none = price j (taker x) := by
  have eq : T _ (before j (taker x)) (sectionAt x none) = sectionAt x none := by
    funext s
    rw [eval]
    have z := congrFun h (s.1,s.2.1,none)
    have yes : mayOffer (s.1,s.2.1,none) := Or.inl rfl
    rw [F,if_pos yes,
      PriceBook.fixed_after_take _ h,section_roll,show jac j none=j by simp [jac]] at z
    exact z
  exact (Arena.unique _ _).unique eq (equation _ _)

def spot (p : Bool) (y : ℝ) :=
  if p then max (-1) (2*y) else min 1 (2*y)

def exercise (i p : Bool) (v z : ℝ) :=
  if p=i then if p then min v z else max v z else v

def optionGame (i : Bool) (z : Table) : Arena.Game (layout Unit) := fun s =>
  let roll := Choice.leaf (Sum.inr (choices (terms false) s ()))
  let exit := Choice.leaf (Sum.inl (z s))
  if s.2.1=i then if s.2.1 then .low roll exit else .high roll exit else roll

def optionPrice (i : Bool) (z : Table) := value _ (optionGame i z)

theorem option_eval (i : Bool) (z x : Table) (s : State) :
    T _ (optionGame i z) x s = exercise i s.2.1 (wait false x s) (z s) := by
  rcases s with ⟨b,_|_,⟨⟩⟩ <;> cases i <;> rfl

theorem option_eq (i : Bool) (z : Table) (s : State) :
    exercise i s.2.1 (wait false (optionPrice i z) s) (z s) = optionPrice i z s :=
  (option_eval _ _ _ _).symm.trans (congrFun (equation _ (optionGame i z)) s)

def offer (x : Node → ℝ) (s : State) := spot s.2.1 (taker x s)

theorem owned_eq {j : Bool} {x : Node → ℝ} (h : F j x = x) (i : Bool) (s : State) :
    exercise i s.2.1 (wait false (sectionAt x (some i)) s) (offer x s) =
      sectionAt x (some i) s := by
  have z := congrFun h (s.1,s.2.1,some i)
  rw [F,PriceBook.fixed_after_take _ h,section_roll,show jac j (some i)=false by simp [jac]] at z
  rcases s with ⟨b,_|_,t⟩ <;> cases i <;>
    simpa [mayOffer,exercise,offer,spot,taker,sectionAt,owned,afterTake] using z

theorem owns {j : Bool} {x : Node → ℝ} (h : F j x = x) (i : Bool) :
    sectionAt x (some i) = optionPrice i (offer x) := by
  have eq : T _ (optionGame i (offer x)) (sectionAt x (some i)) = sectionAt x (some i) :=
    funext fun s => (option_eval _ _ _ _).trans (owned_eq h i s)
  exact (Arena.unique _ _).unique eq (equation _ _)

#print axioms first_price
#print axioms owns
end
end DoubleSix.Center
