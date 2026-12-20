import DoubleSix.RateInteger

/-! A terminating rational algorithm for the exact exponential rate
within any requested positive error. The cost of solving the one-game
tests is prohibitive on a full-size board. -/
namespace DoubleSix.MatchRate
open DoubleSix.Enumerate (Fifteen)
open Real

variable {k : ℕ}

def brackets (size : Fifteen) (k n m : ℕ) : ℚ × ℚ :=
  let p := estimate size k n m
  (p/((k:ℚ)+1),((p:ℚ)+3*n)/k)

theorem base_bounds (kp : 0 < k) :
    1/((k:ℝ)+1) ≤ log (baseQ k) ∧ log (baseQ k) ≤ 1/(k:ℝ) := by
  have p := zero_lt_one.trans (grid kp).base
  have left := log_le_sub_one_of_pos (inv_pos.mpr p)
  rw [log_inv] at left
  have right := log_le_sub_one_of_pos p
  have pos := (Nat.cast_pos.mpr kp : (0:ℝ)<k)
  have eq : 1/((k:ℝ)+1) = 1-(baseQ k:ℝ)⁻¹ := by
    rw [baseQ_real]
    field_simp
  constructor
  · linarith only [left,eq]
  rw [baseQ_real] at right ⊢
  linarith only [right]

theorem bounds (size : Fifteen) (kp : 0 < k) (n m : ℕ) :
    ((brackets size k n m).1 : ℝ) ≤ rate n m ∧ rate n m ≤ ((brackets size k n m).2 : ℝ) := by
  have lo := (grid kp).lower (Nat.cast_nonneg n) (Nat.cast_nonneg m)
  have hi := (grid kp).upper (Nat.cast_nonneg n) (Nat.cast_nonneg m)
  rw [exact_mesh size kp] at lo hi
  simp only [brackets,Rat.cast_div,Rat.cast_natCast,Rat.cast_add,Rat.cast_one,Rat.cast_mul,
    Rat.cast_ofNat]
  have nn := (Nat.cast_nonneg (estimate size k n m) : (0:ℝ) ≤ _)
  constructor
  · rw [← mul_one_div]
    exact (mul_le_mul_of_nonneg_left (base_bounds kp).1 nn).trans lo
  refine hi.trans ?_
  rw [← mul_one_div]
  have nonneg : (0:ℝ) ≤ estimate size k n m + 3*(n:ℝ) := by positivity
  linarith only [mul_le_mul_of_nonneg_left (base_bounds kp).2 nonneg]

theorem width (size : Fifteen) (kp : 0 < k) (n m : ℕ) :
    (brackets size k n m).2 - (brackets size k n m).1 ≤ 4*(n:ℚ)/k := by
  have p : (0:ℚ)<k := Nat.cast_pos.mpr kp
  have bound : (estimate size k n m : ℚ) ≤ (k:ℚ)*n := by exact_mod_cast size_bound size k n m
  simp only [brackets]
  rw [sub_le_iff_le_add,add_comm (4*(n:ℚ)/k),← sub_le_iff_le_add,← sub_div,
    div_le_div_iff₀ p (by positivity)]
  linarith only [bound,Nat.cast_nonneg (α:=ℚ) n]

def approximate (size : Fifteen) (digits n m : ℕ) :=
  brackets size (4*n*2^digits+1) n m

theorem certified (size : Fifteen) (digits n m : ℕ) :
    let r := approximate size digits n m
    (r.1:ℝ) ≤ rate n m ∧ rate n m ≤ (r.2:ℝ) ∧ r.2 - r.1 ≤ 1/(2:ℚ)^digits := by
  have pos : 0 < 4*n*2^digits+1 := Nat.succ_pos _
  have b := bounds size pos n m
  refine ⟨b.1,b.2,(width size pos n m).trans ?_⟩
  push_cast
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  exact le_add_of_nonneg_right (by norm_num)

#print axioms bounds
#print axioms width
#print axioms certified
end DoubleSix.MatchRate
