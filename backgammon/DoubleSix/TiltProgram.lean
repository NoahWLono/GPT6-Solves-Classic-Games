import DoubleSix.TiltTests
import DoubleSix.Circuit

/-! Compile the loss multiplier as one additional variable in the
same rational min, max, scale and sum language as the fixed point. -/
namespace DoubleSix.Tilt.Code
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena DoubleSix.Unlimited
open DoubleSix.Piecewise
open DoubleSix.Circuit (select select_eq total total_eq)
open DoubleSix.Bear (rolls)

abbrev Label := Option Node
abbrev E := Expr Label
abbrev book (x : Label → ℝ) := fun s => x (some s)

variable (s : Node)

def after (d : Roll) (m : Plays s d) : E :=
  if h : finished m.val.2.swap then
    let q : ℚ := Cube.factor m.val.2.2 false Cube.center
    if s.2.1 then .scale (-q) (.state none) else .number q
  else
    let v := turn_valid s.1.property.1 m.property
    let u := turn_unlocked m.property s.1.property.2.1
    .state (some (⟨m.val.2.swap,valid_swap v,u,h⟩,!s.2.1,s.2.2))

theorem after_eq (x : Label → ℝ) (d : Roll) (m : Plays s d) :
    Piecewise.value x (after s d m) =
      cash (x none) (book x) (next basic s s.2.2 d m) := by
  by_cases h : finished m.val.2.swap
  · rw [terminal_cash _ _ _ _ _ h]
    simp only [after,dif_pos h,reward]
    split <;> simp only [Piecewise.value,Rat.cast_neg,Rat.cast_natCast]
    ring
  simp only [after,cash,next,dif_neg h,Sum.elim_inr,Piecewise.value]

def dice (d : Roll) : E :=
  select s.2.1 (after s d (base s d)) ((moves s.1.val d.1 d.2).attach.map (after s d))

theorem dice_eq (x : Label → ℝ) (d : Roll) :
    Piecewise.value x (dice s d) = action (x none) (book x) s d :=
  select_eq s.2.1 x (after s d) (next basic s s.2.2 d)
    (cash (x none) (book x)) (after_eq s x d) (base s d) _

def ave : E := .scale (1/36) (total (rolls.map (dice s)))

theorem ave_eq (x : Label → ℝ) :
    Piecewise.value x (ave s) = Tilt.rolled (x none) (book x) s := by
  rw [ave,Piecewise.value,total_eq x (dice s) _ (dice_eq s x),Tilt.rolled]
  push_cast
  ring

def complete : E :=
  if mayOffer s then
    if s.2.1 then .pick true (ave s)
      (.pick false (.scale (-1) (.state none)) (.scale 2 (ave (afterTake s))))
    else .pick false (ave s)
      (.pick true (.number 1) (.scale 2 (ave (afterTake s))))
  else ave s

theorem complete_eq (x : Label → ℝ) :
    Piecewise.value x (complete s) = update (x none) (book x) s := by
  unfold complete update
  split
  · split <;> simp [Piecewise.value,ave_eq]
  exact ave_eq s x

def start : E := .scale (1/30) (total (Cube.opening.map fun d => dice (toss d) d))

theorem start_eq (x : Label → ℝ) :
    Piecewise.value x start = opening (x none) (book x) := by
  rw [start,Piecewise.value,total_eq x _ _ (fun d => dice_eq (toss d) x d),opening]
  push_cast
  ring

#print axioms complete_eq
#print axioms start_eq
end DoubleSix.Tilt.Code
