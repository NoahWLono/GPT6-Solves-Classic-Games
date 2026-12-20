import DoubleSix.ExpUniform
import DoubleSix.TiltNecessary

/-! A finite one-game test implies a geometric ceiling with universal
prefactor two, independently of the score and of the personal limit. -/
namespace DoubleSix.Exponential
open DoubleSix.Tilt DoubleSix.Contest DoubleSix.Boundary DoubleSix.Series

variable {n m : ℕ} {A L C : ℝ}

theorem repeat_bound (pa : 0 < A) (pl : 0 < L) (n : ℕ) (hp : 0 < m) (d : ℕ) :
    (standard n m * A^n * L^m / 2)^d ≤ standard (d*n) (d*m)*A^(d*n)*L^(d*m) := by
  have f : 0 ≤ standard n m := (baseline (Nat.succ_pos _) _ _).1
  induction d with
  | zero => simp [standard,F]
  | succ d ih =>
    rw [pow_succ,Nat.succ_mul,Nat.succ_mul,pow_add,pow_add]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    have p := mul_le_mul_of_nonneg_right (combined (d*n) (d*m) n hp)
      (show 0 ≤ A^(d*n)*A^n*(L^(d*m)*L^m) by positivity)
    linarith only [p]

theorem constant_two (pa : 0 < A) (pl : 0 < L)
    (ceiling : ∀ n m, Bound A L C n m) (n : ℕ) (hp : 0 < m) :
    standard n m*A^n*L^m ≤ 2 := by
  by_contra! large
  obtain ⟨d,w⟩ := pow_unbounded_of_one_lt C
    (show 1 < standard n m*A^n*L^m/2 by linarith only [large])
  exact (not_lt_of_ge ((repeat_bound pa pl n hp d).trans (ceiling _ _))) w

theorem Test.all (ok : Test A L) (n : ℕ) (hp : 0 < m) :
    standard n m*A^n*L^m ≤ 2 := by
  obtain ⟨_,bound⟩ := ok.prefactor
  exact constant_two (zero_lt_one.trans ok.gain) ok.loss bound n hp

theorem Test.tangent (ok : Test A L) : critical * (A-1) ≤ 1-L := by
  have p := zero_lt_one.trans ok.gain
  have e := ok.loss
  have top : Ceiling A L (2/L) := by
    intro n m
    have q := ok.all n (Nat.succ_pos m)
    have hk := Nat.succ_pos (n+m)
    have room : n+m+1 ≤ 2^(n+m+1) := Nat.lt_two_pow_self.le
    rw [pow_succ,sufficient hk (by omega) (by omega),← mul_assoc] at q
    exact (le_div_iff₀ e).mpr q
  exact top.necessary p.le e.le (by positivity)

#print axioms Test.all
#print axioms Test.tangent
end DoubleSix.Exponential
