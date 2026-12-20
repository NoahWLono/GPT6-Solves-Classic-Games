import DoubleSix.DanceShift

/-! Quantitative separation of the exact security levels. -/
namespace DoubleSix.Dance
open Unlimited Full
noncomputable section
variable {j : Bool} (v : Cash.Board.Solution j) {b : Position}

def gap (s : Node) := v.high s - v.low s

theorem nonneg (s : Node) : 0 ≤ gap v s := sub_nonneg.mpr (v.order s)

theorem reverse_gap (b : Position) : gap v (ours b false) = gap v (ours b true) := by
  rw [gap,gap,← names v]
  change v.high (ours b false) - -v.high (ours b true) =
    v.high (ours b true) - -v.high (ours b false)
  ring

theorem compatible {x : Node → ℝ} (hx : F j x=x) (b : Position) :
    x (ours b false) = max (R j x (ours b false)) (min 1 (2*x (theirs b false))) := by
  have e := congrFun hx (ours b false)
  have yes : mayOffer (ours b false) := Or.inr rfl
  rw [F,if_pos yes,PriceBook.fixed_after_take _ hx] at e
  exact e.symm

theorem center_floor {x : Node → ℝ} (hx : F false x=x) (b : Position) :
    x (b,false,none) ≤ x (ours b false) := by
  let t : Center.State := (b,false,())
  change Center.sectionAt x none t ≤ Center.sectionAt x (some false) t
  rw [Center.first_price hx,Center.owns hx false]
  exact (Center.sandwich (Center.taker x)).1 t

theorem center_offer {x : Node → ℝ} (hx : F j x=x) (b : Position) :
    min 1 (2*x (theirs b false)) ≤ x (b,false,none) := by
  have e := congrFun hx (b,false,none)
  have yes : mayOffer (b,false,none) := Or.inl rfl
  rw [F,if_pos yes,PriceBook.fixed_after_take _ hx] at e
  exact (le_max_right _ _).trans_eq e

variable (f : Five b)
include f

theorem other_gap : 25*gap v (ours b false) ≤ 36*gap v (theirs b false) := by
  have g := grows j v.low f v.high v.order false
  have a : R j v.low (theirs b false) = v.low (theirs b false) :=
    PriceBook.fixed_after_take j v.least.1 (ours b false)
  have z : R j v.high (theirs b false) = v.high (theirs b false) :=
    PriceBook.fixed_after_take j v.greatest.1 (ours b false)
  rw [a,z] at g
  rw [reverse_gap]
  exact g

theorem our_gap : width (mPlus v b) (nMinus v b) ≤ gap v (ours b false) := by
  rcases le_total (width (mPlus v b) (nMinus v b)) 0 with neg|pos
  · exact neg.trans (nonneg v _)
  obtain ⟨p,q,_⟩ := encloses v f (feasible (m_bounds v f).1 pos)
  rw [← width_eq]
  exact sub_le_sub p q

theorem center_gap (w : Cash.Board.Solution false) :
    width (mPlus w b) (nMinus w b) ≤ gap w (b,false,none) := by
  rcases le_total (width (mPlus w b) (nMinus w b)) 0 with neg|pos
  · exact neg.trans (nonneg w _)
  have u := feasible (m_bounds w f).1 pos
  obtain ⟨_,q,r⟩ := encloses w f u
  rw [← width_eq]
  apply sub_le_sub _ ((center_floor w.least.1 b).trans q)
  exact (le_min u.cap (by linarith only [r])).trans (center_offer w.greatest.1 b)

#print axioms our_gap
#print axioms other_gap
#print axioms center_gap
end
end DoubleSix.Dance
