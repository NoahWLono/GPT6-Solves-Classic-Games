import DoubleSix.DanceSides

/-! A simultaneous three-coordinate comparison at a symmetric dance.
Prices outside these entries can only increase. -/
namespace DoubleSix.Dance
open Unlimited Full
noncomputable section

def near (m n : ℝ) := max ((36*n-25*m)/61) ((11*m-18)/25)
def far (m n : ℝ) := (11*m - 25*near m n)/18
def width (m n : ℝ) := min ((97*m-86*n)/61) ((43-11*m)/25)

structure Feasible (m n l h : ℝ) : Prop where
  cap : h ≤ 1
  floor : -l ≤ 3
  raised : 18*h+25*l = 11*m
  wait : 11*n-25*(h/2) ≤ 36*l
  order : l ≤ h

theorem width_eq (m n : ℝ) : far m n-near m n = width m n := by
  unfold width far near
  rcases le_total ((36*n-25*m)/61) ((11*m-18)/25) with le|le
  · rw [max_eq_right le,min_eq_right (by linarith)]
    ring
  rw [max_eq_left le,min_eq_left (by linarith)]
  ring

theorem feasible {m n : ℝ} (low : -3 ≤ m) (pos : 0 ≤ width m n) :
    Feasible m n (near m n) (far m n) := by
  have a : (36*n-25*m)/61 ≤ near m n := le_max_left _ _
  have b : (11*m-18)/25 ≤ near m n := le_max_right _ _
  have z := width_eq m n
  unfold far at *
  constructor <;> linarith

variable {j : Bool} (v : Cash.Board.Solution j) (b : Position) (l h : ℝ)

def raiseBand (s : Node) :=
  if s = ours b false then max (v.high s) h
  else if s = ours b true then max (v.high s) (-l)
  else if s = theirs b false then max (v.high s) (h/2)
  else v.high s

theorem higher : v.high ≤ raiseBand v b l h := by
  intro s
  unfold raiseBand
  split_ifs <;> first | exact le_rfl | exact le_max_left _ _

theorem headroom (a : h ≤ 1) (z : -l ≤ 3) :
    raiseBand v b l h ≤ fun _ => 3 := by
  intro s
  have u := hi_box v s
  change raiseBand v b l h s ≤ 3
  change v.high s ≤ 3 at u
  unfold raiseBand
  split_ifs <;> first | exact u | exact max_le u (by linarith)

theorem shifted :
    h ≤ raiseBand v b l h (ours b false) ∧ -l ≤ raiseBand v b l h (ours b true) ∧
      h/2 ≤ raiseBand v b l h (theirs b false) := by
  simp [raiseBand,ours,theirs]

#print axioms feasible
end
end DoubleSix.Dance
