import DoubleSix.GaussSlope
import DoubleSix.GaussMotion

/-! Three derivatives along the actual single-game displacement.
Control the third uniformly on |z|,j ≤ D and j*s² ≤ 1/2. -/
namespace DoubleSix.Bell
open Real Set
noncomputable section

variable {σ j s D : ℝ} (h : 1 ≤ σ) (z y : ℝ)

def along (h : 1 ≤ σ) (j z y s : ℝ) := tail h (Y j z y s)
def along₁ (h : 1 ≤ σ) (j z y s : ℝ) :=
  -(density h (Y j z y s))*Y₁ j z y s
def along₂ (h : 1 ≤ σ) (j z y s : ℝ) :=
  density h (Y j z y s) * ((1/σ)*Y j z y s*Y₁ j z y s^2 - Y₂ j z y s)
def along₃ (h : 1 ≤ σ) (j z y s : ℝ) :=
  density h (Y j z y s) * polynomial (1/σ) (Y j z y s)
    (Y₁ j z y s) (Y₂ j z y s) (Y₃ j z y s)

theorem d₁ (p : 0 < 1-j*s^2) :
    HasDerivAt (along h j z y) (along₁ h j z y s) s :=
  (derivative_tail h _).comp s (derivative_Y z y p)

theorem d₂ (p : 0 < 1-j*s^2) :
    HasDerivAt (along₁ h j z y) (along₂ h j z y s) s := by
  have a := (derivative_density h _).comp s (derivative_Y z y p)
  refine (a.neg.mul (derivative_Y₁ z y p)).congr_deriv ?_
  simp only [Function.comp_apply,along₂]
  ring

theorem d₃ (p : 0 < 1-j*s^2) :
    HasDerivAt (along₂ h j z y) (along₃ h j z y s) s := by
  have a := (derivative_density h _).comp s (derivative_Y z y p)
  have b := (derivative_Y z y p).const_mul (1/σ)
  have c := (b.mul ((derivative_Y₁ z y p).pow 2)).sub (derivative_Y₂ z y p)
  refine (a.mul c).congr_deriv ?_
  simp only [Function.comp_apply,along₃,polynomial]
  norm_num
  ring

theorem compact (small : j*s^2 ≤ 1/2) : |L j s| ≤ 2 := by
  have t : 1/2 ≤ √(1-j*s^2) := by
    have m : (1/2:ℝ)^2 ≤ 1-j*s^2 := by linarith
    simpa only [sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)] using sqrt_le_sqrt m
  have p : 0 < √(1-j*s^2) := (by norm_num : (0:ℝ) < 1/2).trans_le t
  rw [L,abs_of_pos (inv_pos.mpr p),← one_div,div_le_iff₀ p]
  linarith

def approximation (h : 1 ≤ σ) (j z y s : ℝ) :=
  tail h y + s*(density h y*z) + s^2/2 * (density h y*((1/σ)*y*z^2-j*y))

theorem expansion (p : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j z y s : ℝ, 0 ≤ j → j ≤ D → |z| ≤ D → 0 ≤ s →
      s ≤ 1 → j*s^2 ≤ 1/2 →
      |along h j z y s - approximation h j z y s| ≤ C*s^3 := by
  obtain ⟨C,pc,e⟩ := bounded h p
  refine ⟨C,pc,?_⟩
  intro j z y s pj jd zd ps so small
  have range (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) : j*t^2 ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 2) pj).trans small
  have pos (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) : 0 < 1-j*t^2 := by
    linarith only [range t ht]
  have b (t : ℝ) (ht : t ∈ Icc (0:ℝ) s) : |along₃ h j z y t| ≤ C :=
    e ⟨j,z,L j t,t,Y j z y t⟩ ⟨(abs_of_nonneg pj).le.trans jd,zd,compact (range t ht),
      (abs_of_nonneg ht.1).le.trans (ht.2.trans so)⟩
  have a := quadratic ps pc (fun t ht => d₁ h z y (pos t ht))
    (fun t ht => d₂ h z y (pos t ht)) (fun t ht => d₃ h z y (pos t ht)) b
  obtain ⟨x,l,r⟩ := origin j z y
  simpa only [along,along₁,along₂,approximation,x,l,r,neg_mul_neg,neg_sq] using a

#print axioms expansion
end
end DoubleSix.Bell
