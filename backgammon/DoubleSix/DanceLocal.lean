import DoubleSix.DanceTest

/-! Eliminate the forced passes at a symmetric two-bar position.
First derive the scalar equations, allowing arbitrary fixed points. -/
namespace DoubleSix.Dance
open Unlimited Full Mirror
noncomputable section
def rest (n m : ℝ) := (36*n-25*m)/61
def after (m z : ℝ) := (11*m-25*z)/36
def offer (m z : ℝ) := min 1 (2*after m z)
def choose (u m z : ℝ) := max u (offer m z)

theorem scalar {x c m n : ℝ} (e : x = max (after n (after m x)) c) :
    x = max (rest n m) c := by
  unfold after at e
  unfold rest
  generalize hv : (11*n-25*((11*m-25*x)/36))/36 = v at e
  rcases le_total c v with le|le
  · rw [max_eq_left le] at e
    rw [max_eq_left (by linarith)]
    linarith
  rw [max_eq_right le] at e
  rw [max_eq_right (by linarith)]
  exact e

theorem less_offer {m y z : ℝ} (h : y ≤ z) : offer m z ≤ offer m y :=
  min_le_min le_rfl (by unfold after;linarith)

theorem far_eq (m n : ℝ) : far m n = offer m (rest n m) := by
  unfold far near offer after rest
  rcases le_total ((36*n-25*m)/61) ((11*m-18)/25) with le|le
  · rw [max_eq_right le,min_eq_left (by linarith)]
    ring
  rw [max_eq_left le,min_eq_right (by linarith)]
  ring

variable {j : Bool} {x : Node → ℝ} {b : Position} (f : Five b)
include f

theorem rolls (x : Node → ℝ) (c : Rights) :
    R j x (b,false,c) =
    after (exit j x (b,false,c)) (reverse x (b,false,Mirror.flip c)) := by
  have t : reverse x (b,false,Mirror.flip c) = -x (b,true,c) := by
    rcases c with _|p <;> simp [reverse,Mirror.flip,Exchange.reflect]
  rw [after,t]
  have k : 36*R j x (b,false,c) = 11*exit j x (b,false,c)+25*x (b,true,c) :=
    split_roll j f false c x
  linarith only [k]

theorem opponent (h : F j x=x) :
    x (theirs b false) = after (exit j x (theirs b false)) (reverse x (ours b false)) := by
  have a : R j x (theirs b false) = x (theirs b false) :=
    PriceBook.fixed_after_take j h (ours b false)
  exact a.symm.trans (rolls f x (some true))

theorem owner (h : F j x=x) :
    x (ours b false) = choose
      (rest (exit j x (ours b false)) (exit j (reverse x) (theirs b false)))
      (exit j x (theirs b false)) (reverse x (ours b false)) := by
  have r : R j x (ours b false) =
      after (exit j x (ours b false)) (reverse x (theirs b false)) :=
    rolls f x (some false)
  have e := compatible h b
  rw [r,opponent f (flips h),twice,opponent f h] at e
  exact scalar e

#print axioms owner
end
end DoubleSix.Dance
