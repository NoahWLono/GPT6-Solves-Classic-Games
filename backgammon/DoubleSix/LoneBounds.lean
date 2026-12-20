import DoubleSix.LoneBoundary

/-! Express both facets as a closed price interval. The numerator
and denominator bounds are verified by integer reduction. -/
namespace DoubleSix.Lone
noncomputable section

def S (z y : Nat) := single z y * LoneFirst.table.scale
def O (z y : Nat) := ordinary z y * LoneLast.table.scale
def lowNum := O 7 17 - 3 * S 7 17
def lowDen := O 7 17 - 2 * S 7 17
def highNum := 3 * S 6 13 - O 6 13
def highDen := 2 * S 6 13 - O 6 13
def lower : ℝ := (lowNum : ℝ) / lowDen
def upper : ℝ := (highNum : ℝ) / highDen

theorem low_check : 3*S 7 17 < O 7 17 ∧ 0 < lowDen ∧
    7051264899904761 * lowDen < 10000000000000000 * lowNum ∧
    10000000000000000 * lowNum < 7051264899904762 * lowDen := by decide +kernel

theorem high_check : O 6 13 < 2*S 6 13 ∧ 0 < highDen ∧
    17147501213777757 * highDen < 10000000000000000 * highNum ∧
    10000000000000000 * highNum < 17147501213777758 * highDen := by decide +kernel

theorem decimal (n d i j : Nat) (pd : 0 < d)
    (lo : i*d < 10000000000000000*n) (hi : 10000000000000000*n < j*d) :
    (i:ℝ)/10000000000000000 < (n:ℝ)/d ∧
    (n:ℝ)/d < (j:ℝ)/10000000000000000 := by
  have dp : (0:ℝ) < d := by exact_mod_cast pd
  have big : (0:ℝ) < 10000000000000000 := by norm_num
  rw [div_lt_div_iff₀ big dp,div_lt_div_iff₀ dp big,mul_comm (n:ℝ)]
  exact_mod_cast And.intro lo hi

theorem bracket :
    (7051264899904761/10000000000000000 < lower ∧ lower < 7051264899904762/10000000000000000) ∧
    (17147501213777757/10000000000000000 < upper ∧ upper < 17147501213777758/10000000000000000) := by
  obtain ⟨_,p,l,h⟩ := low_check
  obtain ⟨_,q,k,u⟩ := high_check
  have left := decimal lowNum lowDen 7051264899904761 7051264899904762 p l h
  have right := decimal highNum highDen 17147501213777757 17147501213777758 q k u
  simp only [Nat.cast_ofNat] at left right
  exact ⟨left,right⟩

#print axioms bracket
end
end DoubleSix.Lone
