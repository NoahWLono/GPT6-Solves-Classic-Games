import DoubleSix.StaticBoard
import DoubleSix.DanceSingle

/-! Any local pair can be joined to the global greatest fixed vector.
No assumption on the behavior after a checker move is required. -/
namespace DoubleSix.PassBlock
open Full Unlimited
open Dance (ours theirs)
noncomputable section

variable {j : Bool} (v : Cash.Board.Solution j) (b : Position) (x y : ℝ)

def join (s : Node) :=
  if s = ours b false then max (v.high s) x
  else if s = ours (turn b) true then max (v.high s) (-y)
  else if s = theirs b false then max (v.high s) (other (left j v.high b) y)
  else if s = theirs (turn b) true then max (v.high s) (-other (right j v.high b) x)
  else v.high s

theorem upwards : v.high ≤ join v b x y := by
  intro s
  unfold join
  split_ifs <;> first | exact le_rfl | exact le_max_left _ _

theorem covers :
    x ≤ join v b x y (ours b false) ∧
    -y ≤ join v b x y (ours (turn b) true) ∧
    other (left j v.high b) y ≤ join v b x y (theirs b false) ∧
    -other (right j v.high b) x ≤ join v b x y (theirs (turn b) true) := by
  simp [join,ours,theirs]

theorem raise_left {z w : Node → ℝ} {a : ℝ} (up : z ≤ w)
    (le : -a ≤ w (ours (turn b) true)) :
    other (left j z b) a ≤ F j w (theirs b false) := by
  rw [other_left]
  exact sub_le_sub (moves_mono j up _)
    (mul_le_mul_of_nonneg_left (neg_le.mp le) (prob _).1)

theorem raise_right {z w : Node → ℝ} {a : ℝ} (up : z ≤ w)
    (le : a ≤ w (ours b false)) :
    -other (right j z b) a ≤ F j w (theirs (turn b) true) := by
  rw [other_right]
  exact neg_le_neg (sub_le_sub (neg_le_neg (moves_mono j up _))
    (mul_le_mul_of_nonneg_left le (prob _).1))

#print axioms covers
end
end DoubleSix.PassBlock
