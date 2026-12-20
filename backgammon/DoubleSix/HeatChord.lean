import DoubleSix.HeatPrice

/-! A power at any attainable stake lies below a chord through
zero points and the maximum number of points. Thus the usual fair
opening controls exponential prices uniformly in the cube limit. -/
namespace DoubleSix.Heat
open DoubleSix.Cell DoubleSix.Coordinate
noncomputable section

variable {a b : ℝ} {k d j : ℕ}

theorem tangent (p : 0 ≤ a) (d : ℕ) :
    a^d - 1 ≤ d * a^d * (a-1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.cast_succ,pow_succ]
    have e : 0 ≤ ((d:ℝ)+1)*a^d*(a-1)^2 := by positivity
    linarith only [e,ih]

theorem chord (p : 0 ≤ a) (small : j ≤ d) :
    (d:ℝ) * (a^j-1) ≤ j * (a^d-1) := by
  induction d, small using Nat.le_induction with
  | base => exact le_rfl
  | succ d jd ih =>
    by_cases z : d=0
    · subst d
      obtain rfl : j=0 := by omega
      simp
    have add : a^j - 1 ≤ j * (a^d*(a-1)) := by
      apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (Nat.pos_of_ne_zero z) : (0:ℝ) < d)
      linarith only [ih,mul_le_mul_of_nonneg_left (tangent p d) (Nat.cast_nonneg (α:=ℝ) j)]
    rw [Nat.cast_succ,pow_succ]
    linarith only [ih,add]

def exponential (a b : ℝ) : Prize := fun p j => if p then b^j else a^j

theorem harmless (pa : 1 ≤ a) (pb : 0 ≤ b) (data : a^(D k) + b^(D k) ≤ 2) :
    H k (exponential a b) ≤ 1 := by
  have d : (0:ℝ) < D k := Nat.cast_pos.mpr (lt_trans Nat.zero_lt_one (size k))
  let r := (a^(D k)-1) / (D k:ℝ)
  have low : 0 ≤ r := div_nonneg (sub_nonneg.mpr (one_le_pow₀ pa)) d.le
  let u : Units := ⟨r,1,low⟩
  have e : H k (fun p j => u.eval (z p j)) = 1 := by
    rw [affine,fair]
    simp [u,Units.eval]
  rw [← e]
  refine mono fun p j _ h => ?_
  have rD : r*(D k:ℝ) = a^(D k)-1 := div_mul_cancel₀ _ d.ne'
  cases p
  · change a^j ≤ r*j+1
    apply le_of_mul_le_mul_left _ d
    linarith only [chord (zero_le_one.trans pa) h,congrArg (fun x : ℝ => x * j) rD]
  change b^j ≤ r*(-(j:ℝ))+1
  apply le_of_mul_le_mul_left _ d
  linarith only [chord pb h,congrArg (fun x : ℝ => x * j) rD,
    mul_le_mul_of_nonneg_right data (Nat.cast_nonneg (α:=ℝ) j)]

#print axioms harmless
end
end DoubleSix.Heat
