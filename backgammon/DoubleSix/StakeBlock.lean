import DoubleSix.StakeDual

/-! Every row must pay the two dual bounds. At the opening equal
weights cannot pay the positive one. -/
namespace DoubleSix.Stakes.Split

structure FloorCurve (g l : Curve) (p r : ℝ) : Prop where
  pos : 0 < p
  win : ∀ j : ℕ, 1+p*j ≤ g j
  loss : ∀ j : ℕ, 1-r*(p*j) ≤ l j

variable {g l : Curve} {r p x y z a b : ℝ} {s : ℕ}

section
variable (f : FloorCurve g l p r)
include f

theorem third (w : Range g l s s x y z) :
    3*(x-r*y)*(p*s) ≤ z-x-y := by
  have hi := (w.points 3 (by decide) le_rfl).1
  have m := mul_le_mul_of_nonneg_left (f.win (s*3)) w.left
  have n := mul_le_mul_of_nonneg_left (f.loss (s*3)) w.right
  rw [Nat.cast_mul,Nat.cast_ofNat] at m n
  linarith only [m,n,hi]

theorem frozen_cost (h : Low r) (w : Range g l s (2*s) x y z) :
    face r x y*(p*s) ≤ z-x-y := by
  have hi := w.points 1 le_rfl (by decide)
  rw [mul_one,mul_one] at hi
  have a1 := mul_le_mul_of_nonneg_left (f.win s) w.left
  have a2 := mul_le_mul_of_nonneg_left (f.loss (2*s)) w.right
  have b1 := mul_le_mul_of_nonneg_left (f.loss s) w.left
  have b2 := mul_le_mul_of_nonneg_left (f.win (2*s)) w.right
  rw [Nat.cast_mul,Nat.cast_ofNat] at a2 b2
  apply h.half (mul_nonneg f.pos.le (Nat.cast_nonneg _))
  · linarith only [hi.1,a1,a2]
  linarith only [hi.2,b1,b2]

theorem doubled (h : Low r) (w : Range g l (2*s) (2*s) x y z)
    (prev : face r x y*(p*(↑(2*s:ℕ):ℝ)) ≤ z-x-y) :
    face r y x*(p*s) ≤ z-x-y := by
  have a := third f w
  rw [Nat.cast_mul,Nat.cast_ofNat] at prev a
  apply h.flip (mul_nonneg f.pos.le (Nat.cast_nonneg _)) w.right
  · linarith only [a]
  linarith only [prev]

theorem pays (h : Low r) (plan : Plan g l s x y z) :
    face r x y*(p*s) ≤ z-x-y := by
  have extend {i j q w : ℝ} {s : ℕ} (sh : q ≤ j)
      (low : face r i q*(p*s) ≤ (w-(j-q)*g s)-i-q) :
      face r i j*(p*s) ≤ w-i-j := by
    have paid := mul_le_mul_of_nonneg_left (f.win s) (sub_nonneg.mpr sh)
    have diff := h.pass _ (mul_nonneg f.pos.le (Nat.cast_nonneg s)) sh
    unfold face at low ⊢
    linarith only [low,paid,diff]
  induction plan with
  | rise _ share _ paid ih =>
    apply extend share
    have a := doubled f h paid.here ih
    linarith only [a]
  | stop _ _ share paid => exact extend share (frozen_cost f h paid)
  | blend _ _ _ left right cost ih =>
    have a := frozen_cost f h left
    have b := doubled f h right.here ih
    unfold face at a b ⊢
    linarith only [a,b,cost]

theorem obstruction (h : Low r) (plan : Plan g l 1 1 1 2) : False := by
  have a := pays f h plan
  simp only [face,mul_one,Nat.cast_one] at a
  linarith only [a,mul_pos (sub_pos.mpr h.prices.2.1) f.pos]

theorem below (plan : Plan g l 1 1 1 2) : 1 ≤ r := by
  have a := third f plan.here
  simp only [mul_one,Nat.cast_one] at a
  by_contra! lt
  linarith only [a,mul_pos (sub_pos.mpr lt) f.pos]

end
#print axioms obstruction
end DoubleSix.Stakes.Split
