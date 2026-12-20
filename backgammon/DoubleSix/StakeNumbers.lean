import DoubleSix.StakeBound
import DoubleSix.StakeCatalog

/-! Integer endpoint examples, conditional here on the single-game
principle. Natural-number products are reduced by the kernel. -/
namespace DoubleSix.Stakes.Digits

variable {A B : ℕ} {f : Scores}

def num (A B n m : ℕ) := A^n*(B+1)^(m-1)
def den (A B n m : ℕ) := (A+1)^n*B^(m-1)

theorem Result.positive (h : Result A B) : 0 < A ∧ 0 < B := by
  obtain ⟨a,b,_⟩ := h
  constructor
  · by_contra! d
    have e : A=0 := by omega
    norm_num [e] at a
  by_contra! d
  have e : B=0 := by omega
  norm_num [e] at b

theorem integer (h : Result A B) (g : Principle f) (n m : ℕ) :
    f n m * den A B n m ≤ num A B n m := by
  obtain ⟨a,b⟩ := h.positive
  have bound := h.pair.price g n m
  have ap := (Nat.cast_pos (α:=ℝ)).mpr a
  have bp := (Nat.cast_pos (α:=ℝ)).mpr b
  have u := mul_pos (pow_pos ap n) (pow_pos (add_pos bp zero_lt_one) (m-1))
  rw [div_pow,div_pow,div_mul_div_comm,← mul_div_assoc,div_le_iff₀ u,one_mul] at bound
  simpa only [num,den,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one] using bound

theorem display (h : Result A B) (g : Principle f) (n m p d : ℕ)
    (test : d*num A B n m < p*den A B n m) :
    f n m*d < p := by
  have den_pos : 0 < (den A B n m:ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos h.positive.2))
  apply lt_of_mul_lt_mul_right _ den_pos.le
  rw [mul_comm (f n m),mul_assoc]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (integer h g n m)
    (Nat.cast_nonneg d)) (by exact_mod_cast test)

theorem thousand (g : Principle f) : f 1000 500 * 100000 < 849 := by
  exact_mod_cast display rate_31_18 g 1000 500 849 100000 (by decide +kernel)

theorem twice (g : Principle f) : f 2000 1000 * 10000000 < 761 := by
  exact_mod_cast display rate_31_18 g 2000 1000 761 10000000 (by decide +kernel)

theorem long (g : Principle f) : f 15000 10000 * 10000 < 47 := by
  exact_mod_cast display rate_160_113 g 15000 10000 47 10000 (by decide +kernel)

#print axioms integer
#print axioms thousand
#print axioms twice
#print axioms long
end DoubleSix.Stakes.Digits
