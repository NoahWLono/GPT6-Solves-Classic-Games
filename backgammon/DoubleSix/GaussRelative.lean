import DoubleSix.GaussBox
import DoubleSix.GaussExpansion

/-! A relative Taylor estimate suitable even when the target
probability tends to zero. Uniform on |y| ≤ b and b*s ≤ 1. -/
namespace DoubleSix.Bell
open Real Set
noncomputable section

variable {σ j z s y b D : ℝ} (h : 1 ≤ σ)

theorem scaled_derivative (small : j*s^2 ≤ 1/2) (w : ℝ) :
    density h y * ratio σ j z (L j s) s (s*y) w (w*y) = w^2*along₃ h j z y s := by
  have p : 0 < 1-j*s^2 := by linarith
  have e : L j s ^ 2 * (1-j*s^2) = 1 := by
    rw [L,inv_pow,sq_sqrt p.le,inv_mul_cancel₀ p.ne']
  rw [ratio,diff_eq _ _ _ _ _ e,divided_eq,← mul_assoc]
  have same : density h y * exp (-(((y-z*s)*L j s)^2-y^2)/(2*σ)) = density h (Y j z y s) := by
    simp only [density,kernel,Y,mul_assoc]
    rw [← exp_add]
    congr 2
    ring
  rw [← neg_div,same,mul_left_comm]
  rfl

theorem relative (d : 2 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j z y s b : ℝ, 0 ≤ j → j ≤ D → |z| ≤ D →
    0 ≤ s → j*s^2 ≤ 1/2 → 1 ≤ b → |y| ≤ b → s*b ≤ 1 →
    |along h j z y s - approximation h j z y s| ≤ density h y * C * b^2 * s^3 := by
  obtain ⟨C,pc,e⟩ := box σ D d
  refine ⟨C,pc,?_⟩
  intro j z y s b pj jd zd ps small hb yb sb
  have pb := zero_lt_one.trans_le hb
  have so : s ≤ 1 := (le_mul_of_one_le_right ps hb).trans sb
  have range (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) : j*t^2 ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) pj).trans small
  have pos (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) : 0 < 1-j*t^2 := by
    linarith only [range t ht]
  have ph := density_pos h y
  have bound (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) :
      |along₃ h j z y t| ≤ density h y * C * b^2 := by
    have q : |t*y| ≤ 1 := by
      rw [abs_mul,abs_of_nonneg ht.1]
      exact (mul_le_mul ht.2 yb (abs_nonneg _) ps).trans sb
    have v : |b⁻¹*y| ≤ 1 := by
      rw [abs_mul,abs_of_pos (inv_pos.mpr pb),inv_mul_le_iff₀ pb,mul_one]
      exact yb
    have l := e j z (L j t) t (t*y) b⁻¹ (b⁻¹*y)
      ((abs_of_nonneg pj).le.trans jd) zd (compact (range t ht))
      ((abs_of_nonneg ht.1).le.trans (ht.2.trans so)) q
      (by rw [abs_of_pos (inv_pos.mpr pb)]; exact inv_le_one_of_one_le₀ hb) v
    have a := mul_le_mul_of_nonneg_left l ph.le
    rw [← abs_of_pos ph,← abs_mul,scaled_derivative h (range t ht),abs_mul,
      abs_of_nonneg (sq_nonneg _),inv_pow,abs_of_pos ph,inv_mul_le_iff₀ (pow_pos pb _),
      mul_comm (b^2)] at a
    exact a
  have a := quadratic ps (show 0 ≤ density h y * C * b^2 by positivity)
    (fun t ht => d₁ h z y (pos t ht)) (fun t ht => d₂ h z y (pos t ht))
    (fun t ht => d₃ h z y (pos t ht)) bound
  obtain ⟨x,l,r⟩ := origin j z y
  simpa only [along,along₁,along₂,approximation,x,l,r,neg_mul_neg,neg_sq] using a

#print axioms relative
end
end DoubleSix.Bell
