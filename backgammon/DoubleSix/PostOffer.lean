import DoubleSix.PostScores
import DoubleSix.Dead

/-! For every post-Crawford trailer score, if the leader has borne off
even one checker, offering is optimal. The trailer need not have a man off. -/
namespace DoubleSix.Boundary
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Dead

variable {k n : ℕ}

theorem win_center (k n : ℕ) (used p : Bool) (l : Side) :
    probability.eval ((system k n used).win p none l) =
      if p then 0 else P k (n-Cube.factor l false Cube.center) := by
  change probability.eval (settle _ _ _ (1*Cube.factor l false Cube.center)) = _
  rw [one_mul]
  exact award _ _ _ _ (factor_pos _ _)

theorem win_paid (pos : 0 < k) (n : ℕ) (p : Bool) (l : Side) :
    probability.eval ((system k n true).win p (Post.paid pos) l) =
      if p then 0 else P k (n-2*Cube.factor l false Cube.center) := by
  have e := matched (pos:=pos) (c:=paid) (d:=Post.paid pos) (Or.inr ⟨rfl,rfl⟩) n p l
  rw [← e,identity]
  rfl

theorem pass_price (k n : ℕ) :
    probability.eval ((system k n true).pass false none) = P k (n-1) :=
  award _ _ _ false (Nat.one_pos)

theorem no_redouble (pos : 0 < k) (n : ℕ) (p : Bool) :
    (system k n true).canOffer p (Post.paid pos) = false := by
  cases p <;> simp [system,matchLayer,layer,score,eligible,Post.paid,decode,Cube.stake]

theorem trailer_cube (pos : 0 < k) (h : 1 < n) :
    DeadCube (system k n true) none (Post.paid pos) := by
  refine ⟨(live (pos:=pos) center h).symm.trans (by simp [terms]),
    closed (pos:=pos) center n,Post.take pos,no_redouble pos n,?_⟩
  intro p l
  rw [← reflects,win_center,win_paid]
  cases p
  · exact (sequence pos).decreases (by omega)
  · exact le_rfl

theorem cash (pos : 0 < k) (n : ℕ) : Cash (system k n true) none := by
  constructor
  · intro l hl
    rw [← reflects,win_center,pass_price,Cube.ordinary,if_pos hl]
    exact le_rfl
  · intro l
    rw [← reflects,win_center,pass_price]
    exact ((sequence pos).positive _).le

noncomputable def board (k n : ℕ) (used : Bool) (b : Position) (p : Bool) (c : Capped k) :=
  probability.eval (matchValue k (score n used) (b,p,c))

theorem accepted_offer (pos : 0 < k) (h : 1 < n) (b : Position)
    (take : board k n true b false (Post.paid pos) ≤ P k (n-1)) :
    board k n true b false none = board k n true b false (Post.paid pos) := by
  have ok : value _ (game (system k n true)) (b,false,Post.paid pos) ≤
      (system k n true).pass false none := by
    rw [← reflects,pass_price]
    exact take
  exact congrArg probability.eval (give (trailer_cube pos h) b ok)

theorem offer_after_off (pos : 0 < k) (h : 1 < n) (b : Position) (off : 0 ∈ b.val.2) :
    board k n true b false none =
      min (P k (n-1)) (board k n true b false (Post.paid pos)) := by
  have e := congrArg probability.eval
    (give_after_off (trailer_cube pos h) (cash pos n) b off)
  rw [Coordinate.Units.low,pass_price] at e
  exact e

#print axioms accepted_offer
#print axioms offer_after_off
end DoubleSix.Boundary
