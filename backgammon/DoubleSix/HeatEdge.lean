import DoubleSix.HeatCone
import DoubleSix.StakeMatch
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Uniform in the cap. For positive k a single tested pair of rates
bounds the Crawford edge. In the cubeless case use a wider margin. -/
namespace DoubleSix.Heat
open DoubleSix.Full DoubleSix.Contest DoubleSix.Stakes
noncomputable section

def Q (k : ℕ) : ℝ := if k=0 then 8/7 else 25/24
def margin (k : ℕ) : ℕ := if k=0 then 5 else 1

variable {k n m d : ℕ} {a b q f : ℝ}

theorem gross (k : ℕ) (hn : 0 < n) (hm : 0 < m) :
    F k n m * (Q k)^n ≤ (Q k)^((margin k+1)*m) := by
  by_cases z : k=0
  · subst k
    have c := envelope_law (k:=0) (q:=8/7) (by norm_num) (by norm_num [D])
    have e : F 0 n m ≤ (2:ℝ)^m / (8/7)^n := by
      rw [F,if_neg hn.ne',if_neg hm.ne']
      exact c.price (Contest.live n m)
    have p : 0 < ((8/7:ℝ)^n) := by positivity
    simp only [Q,margin,if_true,pow_mul]
    exact ((le_div_iff₀ p).mp e).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
  have g := Digits.rate_24_12.pair.price (standard (Nat.pos_of_ne_zero z)) n m
  have d : F k n m * ((25/24:ℝ)^n * (12/13)^ (m-1)) ≤ 1 := by
    norm_num at g ⊢
    exact g
  rw [← mul_assoc,show (12/13:ℝ)=(13/12)⁻¹ by norm_num,inv_pow,← div_eq_mul_inv,
    div_le_iff₀ (by positivity),one_mul] at d
  simp only [Q,margin,if_neg z,pow_mul]
  exact d.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 13/12) (Nat.sub_le m 1)).trans
    (pow_le_pow_left₀ (by norm_num) (by norm_num) m))

theorem weaken (pa : 1 ≤ a) (aq : a ≤ q) (lo : 0 ≤ f) (hi : f ≤ 1)
    (cap : f*q^n ≤ q^d) : f*a^n ≤ a^d := by
  have p := zero_le_one.trans pa
  by_cases h : n ≤ d
  · exact (mul_le_of_le_one_left (pow_nonneg p _) hi).trans (pow_le_pow_right₀ pa h)
  have l : d ≤ n := le_of_not_ge h
  have e : f*q^(n-d) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le (pa.trans aq)) d)
    rwa [mul_assoc,← pow_add,Nat.sub_add_cancel l,one_mul]
  have w := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p aq (n-d)) lo).trans e
  rw [show a^n=a^(n-d)*a^d by rw [← pow_add,Nat.sub_add_cancel l],← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg p _) w

theorem product (pa : 1 ≤ a) (pb : 0 ≤ b) (data : a^(D k)+b^(D k) ≤ 2) :
    a*b ≤ 1 := by
  have p := zero_le_one.trans pa
  have d := (size k).le
  have u := chord p d
  have l := chord pb d
  simp only [pow_one,Nat.cast_one,one_mul] at u l
  have z : a+b ≤ 2 := by
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (size k)) : (0:ℝ) < D k)
    linarith only [u,l,data]
  linarith only [mul_le_mul_of_nonneg_left z p,sq_nonneg (a-1)]

theorem capped (pa : 1 ≤ a) (aq : a ≤ Q k) (pb : 0 ≤ b) (low : b ≤ 1)
    (data : a^(D k)+b^(D k) ≤ 2) (hn : 0 < n) (hm : 0 < m) :
    Cost k a b (a^(margin k * D k)) n m := by
  have p := zero_le_one.trans pa
  have enough : D k ≤ margin k * D k :=
    Nat.le_mul_of_pos_left _ (by unfold margin; split <;> decide)
  refine propagated pa pb low (pow_le_pow_right₀ pa enough) data ?_ hn hm
  intro i j pi pj dj
  have v := interval k pi pj
  have e := weaken pa aq v.1 v.2 (gross k pi pj)
  unfold Cost
  rw [← mul_assoc]
  refine (mul_le_mul_of_nonneg_right e (pow_nonneg pb j)).trans ?_
  rw [Nat.add_mul,one_mul,pow_add,mul_assoc,← mul_pow]
  exact (mul_le_of_le_one_right (pow_nonneg p _)
    (pow_le_one₀ (mul_nonneg p pb) (product pa pb data))).trans
    (pow_le_pow_right₀ pa (Nat.mul_le_mul_left _ dj))

#print axioms capped
end
end DoubleSix.Heat
