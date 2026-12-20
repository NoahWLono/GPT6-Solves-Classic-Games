import DoubleSix.ToyVisit

/-! Explicit loss from declaring A the loser at the lottery cutoff.
The lower bound is already valid in a finite tree. -/
namespace DoubleSix.Toy
open DoubleSix.Stakes.Split Seat
noncomputable section

def cut (N k : ℕ) : ℝ := (7/8)^k * (4*N)

theorem cut_nonneg (N k : ℕ) : 0 ≤ cut N k :=
  mul_nonneg (pow_nonneg (by norm_num) _) (mul_nonneg (by norm_num) (Nat.cast_nonneg _))

theorem cut_next (e : ℝ) (N k : ℕ) : e + cut N (k+1) = cost e (cut N k) := by
  unfold cost cut
  rw [pow_succ]
  ring

variable {r e : ℝ} {N n m : ℕ} {P : Award}

theorem iterate_credit (g : Game r N n m) (ep : 0 ≤ e) (pay : Prizes r N n m P e)
    (free : Bool) (k : ℕ) :
    Supports r N n m (D r) (rounds r n m free P k) (e + cut N k) := by
  induction k with
  | zero =>
    have eq : cut N 0 = 4*N := by simp [cut]
    rw [eq,rounds]
    have nonneg := (Nat.cast_nonneg N : (0:ℝ) ≤ N)
    constructor
    · intro s v q; dsimp; linarith only [ep,nonneg]
    · intro s v ns q; dsimp; linarith only [ep]
    intro s v q
    exact (g.over v (g.start q.flip)).trans (by linarith only [ep])
  | succ k ih =>
    rw [cut_next,rounds]
    exact (one_round g (cut_nonneg _ _) pay ih free).delayD free g

theorem initial (g : Game r N n m) (ep : 0 ≤ e) (pay : Prizes r N n m P e)
    (free : Bool) (k : ℕ) :
    0 ≤ opening r n m free P k + (e + cut N (k+1)) ∧
    h r n m + (alpha r-beta r)/2 ≤ opening r n m free P k + (e + cut N (k+1)) := by
  have roll := one_round g (cut_nonneg _ _) pay (iterate_credit g ep pay free k) free
  have v : Valid N 1 := by
    have first := g.npos
    have cap := g.ncap
    unfold Valid; omega
  have a := roll.line 1 v ac
  have b := roll.line 1 v bc
  simp only [S,Nat.cast_one,one_mul] at a b
  rw [cut_next,opening]
  exact ⟨by linarith only [roll.floor _ v ac,roll.floor _ v bc],by linarith only [a,b]⟩

#print axioms initial
end
end DoubleSix.Toy
