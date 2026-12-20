import DoubleSix.DanceExact

/-! The two centered prices use two further checker exits. -/
namespace DoubleSix.Dance
open Unlimited Full Mirror
noncomputable section

def middle (c d u w : ℝ) := max (min (rest c d) (after c w)) u

theorem middle_eq {x y c d u w : ℝ} (hx : x=max (after c y) u)
    (hy : y=max (after d x) w) : x=middle c d u w := by
  have xb := (le_max_left _ _).trans_eq hx.symm
  have yb := (le_max_left _ _).trans_eq hy.symm
  have yw := (le_max_right _ _).trans_eq hy.symm
  apply le_antisymm
  · rcases le_total (after c y) u with lo|lo
    · exact (hx.trans (max_eq_right lo)).le.trans (le_max_right _ _)
    have e := hx.trans (max_eq_left lo)
    unfold after at yb e
    exact le_max_of_le_left (le_min (by unfold rest;linarith) (by unfold after;linarith))
  apply max_le _ ((le_max_right _ _).trans_eq hx.symm)
  rcases le_total (after d x) w with lo|lo
  · rw [max_eq_right lo] at hy
    rw [← hy]
    exact min_le_of_right_le xb
  rw [max_eq_left lo] at hy
  unfold after at hy xb
  exact min_le_of_left_le (by unfold rest;linarith)

variable {j : Bool} {x : Node → ℝ} {b : Position} (f : Five b)
def cashOut (x : Node → ℝ) (b : Position) := min 1 (2*x (theirs b false))
def centered (b : Position) : Node := (b,false,none)
include f

theorem waiting (hx : F j x=x) :
    x (centered b)=max (after (exit j x (centered b)) (reverse x (centered b))) (cashOut x b) := by
  have e := congrFun hx (b,false,none)
  have yes : mayOffer (b,false,none) := Or.inl rfl
  rw [F,if_pos yes,PriceBook.fixed_after_take _ hx,rolls f x none] at e
  exact e.symm

theorem center_price (hx : F j x=x) :
    x (centered b)=middle (exit j x (centered b)) (exit j (reverse x) (centered b))
      (cashOut x b) (cashOut (reverse x) b) := by
  have a := waiting f (flips hx)
  rw [twice] at a
  exact middle_eq (waiting f hx) a

theorem solve_center (v : Cash.Board.Solution j) :
    let H := upperB (mMinus v b) (mPlus v b) (nMinus v b) (nPlus v b)
    let L := lowerB (mMinus v b) (mPlus v b) (nMinus v b) (nPlus v b)
    let U := offer (mPlus v b) L
    let W := offer (mMinus v b) H
    let c := exit j v.high (centered b)
    let d := exit j v.low (centered b)
    v.high (centered b)=middle c d U W ∧ v.low (centered b)=middle d c W U := by
  obtain ⟨_,_,p,q⟩ := solve v f
  constructor
  · rw [center_price f v.greatest.1,names,cashOut,cashOut,p,q]
    rfl
  rw [center_price f v.least.1,opposite,cashOut,cashOut,p,q]
  rfl

#print axioms solve_center
end
end DoubleSix.Dance
