import DoubleSix.StakeDigits

/-! A fixed-precision upper envelope of powers by directed squaring.
Each row only needs powers through degree six. -/
namespace DoubleSix.Stakes.Limb
open Digits

def up (n W : ℕ) := (n+W-1)/W
def square (p W : ℕ) := up (p*p) W

structure Tops (A B W s p q : ℕ) : Prop where
  pos : 0 < W
  earn : Digits.win A s ≤ (p:ℝ)/W
  lose : Digits.loss B s ≤ (q:ℝ)/W

variable {A B W s p q x y z i j : ℕ}

theorem ceiling (n : ℕ) (h : 0 < W) : n ≤ up n W * W := by
  rw [up,Nat.mul_comm]
  have a := Nat.div_add_mod (n+W-1) W
  have b := Nat.mod_lt (n+W-1) h
  omega

theorem Tops.begin (a : 0 < A) (w : 0 < W) :
    Tops A B W 1 (up ((A+1)*W) A) (up (B*W) (B+1)) := by
  have wa : 0 < (W:ℝ) := Nat.cast_pos.mpr w
  constructor
  · exact w
  · rw [win,pow_one,div_le_div_iff₀ (Nat.cast_pos.mpr a) wa]
    exact_mod_cast ceiling ((A+1)*W) a
  rw [loss,pow_one,div_le_div_iff₀ (by positivity) wa]
  exact_mod_cast ceiling (B*W) (Nat.succ_pos B)

theorem lifted {v : ℝ} (w : 0 < W) (pos : 0 ≤ v) (h : v ≤ (p:ℝ)/W) :
    v^2 ≤ (square p W:ℝ)/W := by
  have wn : 0 < (W:ℝ) := Nat.cast_pos.mpr w
  refine le_trans (pow_le_pow_left₀ pos h 2) ?_
  rw [div_pow,sq,sq,div_le_div_iff₀ (mul_pos wn wn) wn,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ wn.le
  exact_mod_cast ceiling (p*p) w

theorem Tops.next (t : Tops A B W s p q) :
    Tops A B W (2*s) (square p W) (square q W) := by
  refine ⟨t.pos,?_,?_⟩
  · rw [Nat.mul_comm,win,pow_mul]
    exact lifted t.pos (by positivity) t.earn
  rw [Nat.mul_comm,loss,pow_mul]
  exact lifted t.pos (by positivity) t.lose

def fits (W x y z p q i j : ℕ) : Bool :=
  decide (x*p^i*W^j + W^i*(y*q^j) ≤ z*W^i*W^j)

theorem fit (t : Tops A B W s p q) (h : fits W x y z p q i j) :
    x*win A (s*i) + y*loss B (s*j) ≤ z := by
  have a := pow_le_pow_left₀ (by unfold win; positivity) t.earn i
  have b := pow_le_pow_left₀ (by unfold loss; positivity) t.lose j
  rw [show win A (s*i)=win A s ^ i by rw [win,win,pow_mul],
      show loss B (s*j)=loss B s ^ j by rw [loss,loss,pow_mul]]
  refine (add_le_add (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg _))).trans ?_
  have w : 0 < (W:ℝ) := Nat.cast_pos.mpr t.pos
  rw [div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,
    div_add_div _ _ (pow_pos w i).ne' (pow_pos w j).ne',
    div_le_iff₀ (mul_pos (pow_pos w _) (pow_pos w _)),← mul_assoc (z:ℝ)]
  rw [fits,decide_eq_true_eq] at h
  exact_mod_cast h

#print axioms Tops.next
#print axioms fit
end DoubleSix.Stakes.Limb
