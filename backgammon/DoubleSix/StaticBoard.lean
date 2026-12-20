import DoubleSix.StaticSplit
import DoubleSix.StaticSolve

/-! Apply the scalar equations to the two orientations of a full board.
In permanent player 0 signs y is the negative player 1 rolling price. -/
namespace DoubleSix.PassBlock
open Full Unlimited
open Dance (ours theirs)
noncomputable section

def left (j : Bool) (x : Node → ℝ) (b : Position) : Data :=
  ⟨weight b.val,moved j x (theirs b false),moved j x (ours b false),moved j x (b,false,none)⟩
def right (j : Bool) (x : Node → ℝ) (b : Position) : Data :=
  ⟨weight b.val.swap,-moved j x (theirs (turn b) true),-moved j x (ours (turn b) true),
    -moved j x (turn b,true,none)⟩

variable {j : Bool} (x : Node → ℝ) (b : Position)

theorem ok : Transient (left j x b) (right j x b) :=
  ⟨(prob _).1,(prob _).1,transient b⟩

theorem rate (free : 25 ∉ b.val.1 ∨ 25 ∉ b.val.2) :
    slope (left j x b) (right j x b) ≤ 4/9 := multiplier b free

theorem other_left :
    F j x (theirs b false) = other (left j x b) (-x (ours (turn b) true)) := by
  change R j x (theirs b false) = moved j x (theirs b false) - weight b.val * -x (ours (turn b) true)
  rw [separated,mul_neg,sub_neg_eq_add]
  rfl

theorem other_right :
    F j x (theirs (turn b) true) = -other (right j x b) (x (ours b false)) := by
  change R j x (theirs (turn b) true) =
    -(-moved j x (theirs (turn b) true) - weight b.val.swap*x (ours b false))
  rw [separated,sub_eq_add_neg,neg_add,neg_neg,neg_neg]
  rfl

theorem own_left :
    F j x (ours b false) =
      max ((left j x b).n + (left j x b).p*x (theirs (turn b) true))
          (quote (left j x b) (-x (ours (turn b) true))) := by
  change max (R j x (ours b false)) (min 1 (2*F j x (theirs b false))) = _
  rw [other_left,separated]
  rfl

theorem own_right :
    -F j x (ours (turn b) true) =
      max ((right j x b).n - (right j x b).p*x (theirs b false))
          (quote (right j x b) (x (ours b false))) := by
  change -min (R j x (ours (turn b) true)) (max (-1) (2*F j x (theirs (turn b) true))) = _
  rw [← Exchange.negative_max,← Exchange.negative_min,other_right,separated,neg_add,
    neg_neg,mul_neg,neg_neg]
  rfl

variable {x} (hx : F j x=x)
include hx

theorem fixed : Pair (left j x b) (right j x b) (x (ours b false)) (-x (ours (turn b) true)) := by
  have a := other_left (j:=j) x b
  have d := other_right (j:=j) x b
  have e := own_left (j:=j) x b
  have g := own_right (j:=j) x b
  rw [hx] at a d e g
  rw [d,mul_neg,← sub_eq_add_neg] at e
  rw [a] at g
  exact ⟨e,g⟩

theorem settled (free : 25 ∉ b.val.1 ∨ 25 ∉ b.val.2) :
    x (ours b false) = high (left j x b) (right j x b) ∧
    -x (ours (turn b) true) = low (left j x b) (right j x b) :=
  unique (ok x b) (lt_of_le_of_lt (rate x b free) (by norm_num)) (fixed b hx)

#print axioms fixed
#print axioms settled
end
end DoubleSix.PassBlock
