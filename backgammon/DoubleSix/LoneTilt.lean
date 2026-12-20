import DoubleSix.LoneHighRank
import DoubleSix.LoneSolution

/-! Certificate for arbitrary real rewards distinguished by winner
and the loser's final distance band. -/
namespace DoubleSix.Lone
noncomputable section

def variation (z y : Nat) : ℝ :=
  (code LoneHigh.table (chosenY z y) z : ℝ) - code LoneHigh.table (rivalY z y) z

theorem variation_abs (z y : Nat) : |variation z y| = (drift z y : ℝ) := by
  unfold variation drift
  generalize code LoneHigh.table (chosenY z y) z = x
  generalize code LoneHigh.table (rivalY z y) z = v
  change |(x:ℝ) - v| = ((x-v+(v-x) : Nat) : ℝ)
  rcases le_total x v with h|h
  · rw [Nat.sub_eq_zero_of_le h,Nat.zero_add,Nat.cast_sub h,abs_of_nonpos]
    · ring
    exact sub_nonpos.mpr (by exact_mod_cast h)
  rw [Nat.sub_eq_zero_of_le h,Nat.add_zero,Nat.cast_sub h,abs_of_nonneg]
  exact sub_nonneg.mpr (by exact_mod_cast h)

def Tilt (a b c : ℝ) := |c| * drift 6 13 ≤ gap a b 6 13 ∧
  |c| * drift 7 17 ≤ gap a b 7 17

variable {a b c : ℝ} {z y : Nat}

theorem det_real : (det : ℝ) =
    (single 6 13:ℝ)*ordinary 7 17 - (ordinary 6 13:ℝ)*single 7 17 := by
  unfold det
  rw [Nat.cast_sub (Nat.lt_of_sub_pos determinant).le,Nat.cast_mul,Nat.cast_mul]

theorem decompose (a b : ℝ) (crit : Comparison z y) :
    (det : ℝ) * gap a b z y = (leftMult z y:ℝ) * gap a b 6 13 +
    (rightMult z y:ℝ) * gap a b 7 17 := by
  have hi : ordinary z y * single 7 17 ≤ single z y * ordinary 7 17 := by
    rw [Nat.mul_comm (single z y)]
    exact (ranked crit).2.2.2
  have lo : ordinary 6 13 * single z y ≤ single 6 13 * ordinary z y := by
    rw [Nat.mul_comm (single 6 13)]
    exact (ranked crit).2.2.1
  rw [det_real]
  unfold leftMult rightMult gap
  rw [Nat.cast_sub hi,Nat.cast_sub lo]
  simp only [Nat.cast_mul]
  ring

theorem drift_le (crit : Comparison z y) (h : Tilt a b c) :
    |c| * drift z y ≤ gap a b z y := by
  have cert : (det:ℝ) * drift z y ≤ (leftMult z y:ℝ) * drift 6 13 +
      (rightMult z y:ℝ) * drift 7 17 := by
    exact_mod_cast bounded crit
  apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr determinant : (0:ℝ)<det)
  rw [decompose a b crit]
  have hl := mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg (α:=ℝ) (leftMult z y))
  have hr := mul_le_mul_of_nonneg_left h.2 (Nat.cast_nonneg (α:=ℝ) (rightMult z y))
  linarith only [hl,hr,mul_le_mul_of_nonneg_left cert (abs_nonneg c)]

theorem tilt_test (z y : Nat) (a b c : ℝ) :
    |c| * drift z y ≤ gap a b z y ↔
    ∀ j, 0 ≤ gap a b z y + sign j * c * variation z y := by
  rw [← variation_abs,← abs_mul,abs_le]
  simp only [Bool.forall_bool,sign,if_true,Bool.false_eq_true,if_false]
  constructor
  · rintro ⟨l,r⟩
    constructor <;> linarith
  rintro ⟨l,r⟩
  constructor <;> linarith

#print axioms drift_le
end
end DoubleSix.Lone
