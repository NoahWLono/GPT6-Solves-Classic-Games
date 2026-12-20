import DoubleSix.LoneCore

/-! Additional unsigned observable for four distinct terminal payoffs. -/
namespace DoubleSix.Lone
open DoubleSix.Bear (rolls)

def highNext (t : Chart) (u : Route) :=
  if u.x=0 then (if 19≤u.y then t.scale else 0) else code t u.y u.x

def highEq (t : Chart) (x y : Nat) :=
  (rolls.map fun r => highNext t (choice x y r)).sum = 36*code t x y

instance (t : Chart) (x y : Nat) : Decidable (highEq t x y) := by unfold highEq; infer_instance

def highRow (t : Chart) (x : Nat) := (List.range 26).all fun y =>
  if live x y then decide (highEq t x y) else true

def HighValid (t : Chart) := 0 < t.scale ∧ ∀ x y, live x y → highEq t x y

theorem high_valid {t : Chart} (p : 0 < t.scale) (done : ∀ x ∈ List.range 26, highRow t x = true) :
    HighValid t := by
  refine ⟨p,?_⟩
  intro x y h
  have m := done x (List.mem_range.mpr (Nat.lt_succ_of_le h.2.1))
  have g := List.all_eq_true.mp m y (List.mem_range.mpr (Nat.lt_succ_of_le h.2.2.2.1))
  simpa only [if_pos h,decide_eq_true_eq] using g

end DoubleSix.Lone
