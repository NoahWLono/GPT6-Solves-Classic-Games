import DoubleSix.LoneBounds

/-! Low and high refer to the opposing checker's distance at
the end of play. No positivity assumptions on the two prizes. -/
namespace DoubleSix.Lone
noncomputable section
open DoubleSix.Full

def ds : ℝ := LoneLast.table.scale
def do' : ℝ := LoneFirst.table.scale

theorem ds_pos : 0 < ds := Nat.cast_pos.mpr LoneLast.sound.1
theorem do_pos : 0 < do' := Nat.cast_pos.mpr LoneFirst.sound.1

def mixS (p q : ℝ) := (3*p - 2*q) / ds
def mixO (p q : ℝ) := (q - p) / do'

theorem mix_prize (p q : ℝ) (y : Nat) :
    purse (mixS p q) (mixO p q) y = if 19≤y then q else p := by
  change mixS p q * ds + mixO p q * (if 19 ≤ y then 3 else 2) * do' = _
  rw [mul_right_comm (mixO p q),mixS,mixO,div_mul_cancel₀ _ ds_pos.ne',
    div_mul_cancel₀ _ do_pos.ne']
  split <;> ring

theorem mix_gap (p q : ℝ) (z y : Nat) :
    gap (mixS p q) (mixO p q) z y * (ds*do') =
    p * (3*S z y - (O z y : ℝ)) + q * (O z y - 2*(S z y : ℝ)) := by
  have s : (S z y : ℝ) = single z y * do' := Nat.cast_mul _ _
  have o : (O z y : ℝ) = ordinary z y * ds := Nat.cast_mul _ _
  rw [s,o]
  unfold gap mixS mixO
  have hp := ds_pos.ne'
  have hq := do_pos.ne'
  field_simp
  ring

theorem low_facet (p q : ℝ) : 0 ≤ gap (mixS p q) (mixO p q) 7 17 ↔ p*lower ≤ q := by
  have dp : 0 < (lowDen:ℝ) := Nat.cast_pos.mpr low_check.2.1
  have gt := low_check.1
  have lt : 2*S 7 17 ≤ O 7 17 := by omega
  rw [← mul_nonneg_iff_of_pos_right (mul_pos ds_pos do_pos),mix_gap,lower,← mul_div_assoc,
      div_le_iff₀ dp]
  unfold lowNum lowDen
  rw [Nat.cast_sub gt.le,Nat.cast_sub lt,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  constructor <;> intro h <;> linarith only [h]

theorem high_facet (p q : ℝ) : 0 ≤ gap (mixS p q) (mixO p q) 6 13 ↔ q ≤ p*upper := by
  have dp : 0 < (highDen:ℝ) := Nat.cast_pos.mpr high_check.2.1
  have gt := high_check.1
  have lt : O 6 13 ≤ 3*S 6 13 := by omega
  rw [← mul_nonneg_iff_of_pos_right (mul_pos ds_pos do_pos),mix_gap,upper,← mul_div_assoc,
      le_div_iff₀ dp]
  unfold highNum highDen
  rw [Nat.cast_sub lt,Nat.cast_sub gt.le,Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat]
  constructor <;> intro h <;> linarith only [h]

theorem price_range (p q : ℝ) : Cone (mixS p q) (mixO p q) ↔ p*lower ≤ q ∧ q ≤ p*upper := by
  rw [Cone,low_facet,high_facet,and_comm]

theorem exact_interval {r : Terms Unit} {p q : ℝ}
    (law : WinLaw r (mixS p q) (mixO p q)) :
    Optimal r ↔ p*lower ≤ q ∧ q ≤ p*upper :=
  (sharp law).trans (price_range p q)

#print axioms exact_interval
end
end DoubleSix.Lone
