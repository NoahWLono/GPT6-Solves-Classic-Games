import DoubleSix.TiltCompare

/-! The generating-function obstruction needs no infinite series.
Sum the weighted lower comparison over a single finite score diagonal. -/
namespace DoubleSix.Tilt
open DoubleSix.Contest Finset
noncomputable section

abbrev Array2 := ℕ → ℕ → ℝ
def row (f : Array2) (s : ℕ) : ℝ := ∑ n ∈ range (s+1), f n (s-n)
def prevN (f : Array2) : Array2
  | 0,_ => 0
  | n+1,m => f n m
def prevM (f : Array2) : Array2
  | _,0 => 0
  | n,m+1 => f n m

theorem rowN (f : Array2) (s : ℕ) : row (prevN f) (s+1) = row f s := by
  unfold row
  rw [sum_range_succ']
  simp [prevN]

theorem rowM (f : Array2) (s : ℕ) : row (prevM f) (s+1) = row f s := by
  unfold row
  rw [sum_range_succ,Nat.sub_self,prevM,add_zero]
  refine sum_congr rfl fun n hn => ?_
  have t := mem_range.mp hn
  rw [show s+1-n=s-n+1 by omega,prevM]

variable {f : Array2} {r A L c d : ℝ}

theorem diagonal_step (law : ∀ n m, c * prevN f n m + d * prevM f n m ≤ (r+1)*f n m)
    (s : ℕ) : (c+d)*row f s ≤ (r+1)*row f (s+1) := by
  have q : c*row (prevN f) (s+1)+d*row (prevM f) (s+1) ≤ (r+1)*row f (s+1) := by
    unfold row
    rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun n _ => law n _
  rwa [rowN,rowM,← add_mul] at q

def weighted (r A L : ℝ) : Array2 :=
  fun n m => bank r n (m+1) * A^n * L^m

theorem weighted_step (lo : 1 ≤ r) (pl : 0 ≤ L) (n m : ℕ) :
    r*A * prevN (weighted r A L) n m + L * prevM (weighted r A L) n m ≤
    (r+1)*weighted r A L n m := by
  have rp := zero_le_one.trans lo
  cases n with
  | zero =>
    cases m with
    | zero => simpa [weighted,prevN,prevM,top_row] using
        (mul_nonneg (add_nonneg rp zero_le_one) rp)
    | succ m =>
      simp only [weighted,prevN,prevM,top_row,pow_zero,mul_one,mul_zero,zero_add,pow_succ]
      have p := mul_nonneg rp (Nat.cast_nonneg (α:=ℝ) (m+1))
      have a := mul_nonneg rp p
      have b := mul_nonneg (add_nonneg rp zero_le_one) rp
      rw [Nat.cast_succ (m+1)]
      have hp := mul_nonneg (add_nonneg a b) (mul_nonneg (pow_nonneg pl m) pl)
      linarith only [hp]
  | succ n =>
    cases m with
    | zero =>
      simp only [prevN,prevM,weighted,pow_zero,mul_one,mul_zero,add_zero,pow_succ]
      have h := bank_balance lo n 0
      rw [bank.eq_1,add_zero] at h
      exact le_of_eq (by linarith only [congrArg (·*(A^n*A)) h])
    | succ m =>
      simp only [prevN,prevM,weighted,pow_succ]
      exact le_of_eq (by linarith only [congrArg (·*(A^n*A)*(L^m*L)) (bank_balance lo n (m+1))])

theorem lower_sum (lo : 1 ≤ r) (pa : 0 ≤ A) (pl : 0 ≤ L) (s : ℕ) :
    ((r*A+L)/(r+1))^s ≤ row (weighted r A L) s := by
  have rp := zero_le_one.trans lo
  induction s with
  | zero => simpa [row,weighted,top_row] using lo
  | succ s ih =>
    rw [pow_succ',div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < r+1),mul_comm _ (r+1)]
    exact (mul_le_mul_of_nonneg_left ih (by positivity)).trans
      (diagonal_step (weighted_step (A:=A) lo pl) s)

#print axioms lower_sum
end
end DoubleSix.Tilt
