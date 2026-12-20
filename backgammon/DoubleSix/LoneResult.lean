import DoubleSix.LoneDigits

/-! Three exact fractions, including the sharp common-policy radius.
The natural-number checks do not rely on a decimal approximation. -/
namespace DoubleSix.Lone.Toss
open Digits
noncomputable section

theorem cross {a b c d : ℕ} (eq : 0 < b ∧ 0 < d ∧ a*d=c*b) :
    (a:ℝ)/b = (c:ℝ)/d := by
  rw [div_eq_div_iff (Nat.cast_ne_zero.mpr eq.1.ne') (Nat.cast_ne_zero.mpr eq.2.1.ne')]
  exact_mod_cast eq.2.2

theorem exact_chance : chance = (Digits.highNum:ℝ)/Digits.highDen := by
  unfold chance
  exact @cross count capacity Digits.highNum Digits.highDen checks.1

theorem exact_coefficient : coefficient = (slopeNum:ℝ)/slopeDen :=
  certified.trans (cross checks.2.1)

theorem rad (a b e f g : ℝ) (pos : 0 < b) (same : 5*b=a+6*g) :
    (e/f)/(5-a/b) = (e*b)/(f*(6*g)) := by
  have t : 5-a/b = (6*g)/b := by
    rw [eq_div_iff pos.ne',sub_mul,div_mul_cancel₀ _ pos.ne']
    linarith only [same]
  rw [t]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring

theorem exact_radius : radius = (radiusNum:ℝ)/radiusDen := by
  refine Eq.trans ?_ (cross checks.2.2)
  rw [radius,certified,edge,radNum,radDen]
  simp only [Nat.cast_mul,Nat.cast_ofNat,do']
  apply rad _ _ _ _ (capacity:ℝ) (Nat.cast_pos.mpr checks.2.1.1)
  rw [bottom,top]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem result (u : ℝ) :
    let σ := (slopeNum:ℝ)/slopeDen
    let δ := (radiusNum:ℝ)/radiusDen
    (Optimal (adjust u σ).terms ↔ |u| ≤ δ) ∧
    (|u| ≤ δ → opening (adjust u σ) = 0) := by
  dsimp only
  rw [← exact_coefficient,← exact_radius]
  exact ⟨guard _,neutral⟩

#print axioms exact_chance
#print axioms result
end
end DoubleSix.Lone.Toss
