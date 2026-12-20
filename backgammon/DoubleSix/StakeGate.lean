import DoubleSix.StakeAdvance
import DoubleSix.StakeBatch
import DoubleSix.StakeNumbers

/-! Algebra of the split at a cube decision, and exact applications
of the resulting integer certificates. -/
namespace DoubleSix.Stakes
variable {f : Scores}

theorem blend_offer {x y z p q u v a b c d e g : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hq : 0 ≤ q) (lx : 0 ≤ x-q)
    (r : x*a + y*c ≤ z) (pass : x*b + y*d ≤ z)
    (stop : (x-q)*a + (y-p)*e ≤ u)
    (take : p*e + q*g ≤ v) (sum : u+v ≤ z) :
    x*min a (max b g) + y*max c (min d e) ≤ z := by
  apply roll_offer
  · exact le_trans (add_le_add_right (mul_le_mul_of_nonneg_left (min_le_left _ _) hx) _) r
  rcases le_total g b with h|h
  · rw [max_eq_left h]
    exact le_trans (add_le_add (mul_le_mul_of_nonneg_left (min_le_right _ _) hx)
      (mul_le_mul_of_nonneg_left (min_le_left _ _) hy)) pass
  rw [max_eq_right h]
  have s := mul_le_mul_of_nonneg_left (min_le_left a g) lx
  have t := mul_le_mul_of_nonneg_left (min_le_right a g) hq
  have j := mul_le_mul_of_nonneg_left (min_le_right d e) hy
  linarith only [s,t,j,stop,take,sum]

theorem close_race (g : Principle f) : f 13000 10000 * 1000 < 184 := by
  exact_mod_cast Digits.display Limb.pair_390_316 g 13000 10000 184 1000 (by decide +kernel)

theorem mid_race (g : Principle f) : f 14000 10000 * 100000 < 398 := by
  exact_mod_cast Digits.display Limb.pair_220_172 g 14000 10000 398 100000 (by decide +kernel)

theorem far_race (g : Principle f) : f 15000 10000 * 1000000000 < 1229 := by
  exact_mod_cast Digits.display Limb.pair_96_70 g 15000 10000 1229 1000000000 (by decide +kernel)

#print axioms blend_offer
#print axioms close_race
#print axioms mid_race
#print axioms far_race
end DoubleSix.Stakes
