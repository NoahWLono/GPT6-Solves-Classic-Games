import DoubleSix.Rules
import DoubleSix.Bear

/-! One live checker each, all 24 points and the bar. A word of dice
determines one maximal prefix. Retain all orders of maximum priority.
A code stores D*(3+equity) in the current roller's perspective. -/
namespace DoubleSix.Lone
open DoubleSix.Rules
open DoubleSix.Bear (rolls)

structure Route where
  path : Path
  x : Nat
  y : Nat
deriving Repr

def hit (x y d : Nat) := if d < x ∧ x-d+y = 25 then 25 else y

def play (x y : Nat) : List Nat → Route
  | [] => ⟨[],x,y⟩
  | d::ds =>
    if x = 0 then ⟨[],x,y⟩ else
      let u := play (x-d) (hit x y d) ds
      ⟨(d,x)::u.path,u.x,u.y⟩

def word (d e : Nat) := if d=e then [d,d,d,d] else [d,e]
def route (x y d e : Nat) := play x y (word d e)

def live (x y : Nat) : Prop := 0<x ∧ x≤25 ∧ 0<y ∧ y≤25 ∧ x+y≠25

instance (x y : Nat) : Decidable (live x y) := by unfold live; infer_instance

def prize (last : Bool) (y : Nat) : Nat := if last then 1 else if 19≤y then 3 else 2

structure Chart where
  scale : Nat
  last : Bool
  packed : Nat → Nat

def code (t : Chart) (x y : Nat) := (t.packed x >>> (512*y)) % (2^512)
def after (t : Chart) (u : Route) :=
  if u.x=0 then (3-prize t.last u.y)*t.scale else code t u.y u.x

/-- Choose the first die d if and only if it meets the use rules
and realizes the following preference in the two-order case:
hit with more than six left, play past with six or less. -/
def lead (x y d e : Nat) : Bool :=
  if x ≤ d then decide (x ≤ e ∧ e ≤ d)
  else if x ≤ e then true
  else if 6 < x-(d+e) then decide (x+y=25+d)
  else decide (x+y≠25+d)

def choice (x y : Nat) (r : Nat × Nat) :=
  if lead x y r.1 r.2 then route x y r.1 r.2 else route x y r.2 r.1

def best (t : Chart) (x y : Nat) (r : Nat × Nat) := after t (choice x y r)

def correct (t : Chart) (x y : Nat) :=
  (rolls.map (best t x y)).sum + 36*code t x y = 216*t.scale

instance (t : Chart) (x y : Nat) : Decidable (correct t x y) := by unfold correct; infer_instance

def vetted (t : Chart) (x : Nat) := (List.range 26).all fun y =>
  if live x y then decide (correct t x y) else true

def Certified (t : Chart) : Prop := 0 < t.scale ∧ ∀ x y, live x y → correct t x y

theorem checked {t : Chart} (p : 0 < t.scale) (done : ∀ x ∈ List.range 26, vetted t x = true) :
    Certified t := by
  refine ⟨p,?_⟩
  intro x y h
  have m := done x (List.mem_range.mpr (Nat.lt_succ_of_le h.2.1))
  have g := List.all_eq_true.mp m y (List.mem_range.mpr (Nat.lt_succ_of_le h.2.2.2.1))
  simpa only [if_pos h,decide_eq_true_eq] using g

end DoubleSix.Lone
