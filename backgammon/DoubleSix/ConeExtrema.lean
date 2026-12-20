import DoubleSix.ConeBoard
import DoubleSix.StaticLimit

/-! The full game must have at least the spread between the prices of
any two roots in the same frozen block of any real solution. The input
solution may be unrelated to either extreme. -/
namespace DoubleSix.PassBlock
open Full Unlimited
open Dance (ours theirs)
open Mirror (reverse)
noncomputable section
variable {j : Bool} {x : Node → ℝ}

theorem reverse_move (j : Bool) (x : Node → ℝ) (b : Position) (p : Bool) (r : Rights) :
    moved j (reverse x) (b,p,r) = -moved j x (b,!p,Mirror.flip r) := by
  have e : R j (reverse x) (b,p,r) = -R j x (b,!p,Mirror.flip r) :=
    congrFun (Mirror.rolled j x) (b,p,r)
  rw [separated,separated] at e
  have k : reverse x (nextUp (b,p,r)) = -x (nextUp (b,!p,Mirror.flip r)) := rfl
  rw [k,mul_neg] at e
  simp only at e
  linarith

theorem reverse_left (j : Bool) (x : Node → ℝ) (b : Position) :
    left j (reverse x) (turn b) = right j x b := by
  simp [left,right,ours,theirs,reverse_move,Mirror.flip]
  rfl

theorem reverse_right (j : Bool) (x : Node → ℝ) (b : Position) :
    right j (reverse x) (turn b) = left j x b := by
  simp [left,right,ours,theirs,reverse_move,Mirror.flip,twice]
  rfl

variable (v : Cash.Board.Solution j) (b : Position)

theorem bound_block (fx : x ≤ F j x) :
    Below (answer (left j x b) (right j x b)) (capture v.high b) := by
  have r := jump_mono j (greatest_post v (below j fx))
  rw [computes v] at r
  have z := monotone_capture r b
  rw [jump,read] at z
  exact z

theorem bound_both (fx : F j x=x) :
    let s := left j x b
    let t := right j x b
    Below (answer s t) (capture v.high b) ∧
    Below (answer t s) (capture v.high (turn b)) := by
  have a := bound_block v (turn b) (Dance.flips fx).ge
  rw [reverse_left,reverse_right] at a
  exact ⟨bound_block v b fx.ge,a⟩

theorem bound_first (fx : F j x=x) :
    v.low (ours b false) ≤ low (right j x b) (left j x b) ∧
    high (left j x b) (right j x b) ≤ v.high (ours b false) := by
  obtain ⟨a,d⟩ := bound_both v b fx
  rw [← Dance.names v]
  exact ⟨d.y,a.x⟩

theorem bound_second (fx : F j x=x) :
    v.low (theirs b false) ≤ other (left j x b) (high (right j x b) (left j x b)) ∧
    other (left j x b) (low (left j x b) (right j x b)) ≤ v.high (theirs b false) := by
  obtain ⟨a,d⟩ := bound_both v b fx
  rw [← Dance.names v]
  exact ⟨d.b,a.a⟩

theorem separation (fx : F j x=x) (p : Branching (left j x b) (right j x b)) :
    let gap := v.high (ours b false)-v.low (ours b false)
    let w := starts (left j x b) (right j x b)-ends (left j x b) (right j x b)
    0 < w ∧ w ≤ gap := by
  have h := ok (j:=j) x b
  obtain ⟨l,r⟩ := bound_first v b fx
  obtain ⟨a,d⟩ := spread h p
  rw [a] at l
  rw [d] at r
  exact ⟨sub_pos.mpr ((exposed h).mp p).1,sub_le_sub r l⟩

theorem separation_other (fx : F j x=x) (p : Branching (left j x b) (right j x b)) :
    let gap := v.high (theirs b false)-v.low (theirs b false)
    let w := starts (right j x b) (left j x b)-ends (right j x b) (left j x b)
    0 < weight b.val*w ∧ weight b.val*w ≤ gap := by
  have h := ok (j:=j) x b
  obtain ⟨l,r⟩ := bound_second v b fx
  obtain ⟨a,d⟩ := spread h.turn (p.turn h)
  rw [d] at l
  rw [a] at r
  have u := ((exposed h.turn).mp (p.turn h)).1
  have pos : 0 < weight b.val := by
    rcases (possible fx p).2.2 with ⟨f,_⟩|⟨f,_⟩ <;> norm_num [weight,f]
  refine ⟨mul_pos pos (sub_pos.mpr u),le_trans ?_ (sub_le_sub r l)⟩
  change (left j x b).p * (_-_) ≤ _-_
  unfold other
  linarith

#print axioms bound_both
#print axioms separation
#print axioms separation_other
end
end DoubleSix.PassBlock
