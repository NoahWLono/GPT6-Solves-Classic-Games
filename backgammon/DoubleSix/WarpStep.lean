import DoubleSix.WarpZone

/-! Pay for the rounding of the remaining match length and the curvature
of the spatial shift by a logarithmic adjustment. -/
namespace DoubleSix.Heat.Warp
open DoubleSix.Bell Real
noncomputable section
variable {k : ℕ} {t x C j a d e : ℝ}

theorem line (pt : 0 < t) (jt : j < t) (x a : ℝ) :
    (x-a)^2/(t-j) = x^2/t+j*(x/t)^2-2*(x/t)*a+(a-j*(x/t))^2/(t-j) := by
  have p := sub_pos.mpr jt
  field_simp
  ring

theorem rest (pt : 0 < t) (jt : 2*j ≤ t) (pj : 0 ≤ j) (jd : j ≤ d)
    (ad : |a| ≤ d) (xu : |x/t| ≤ 1) : (a-j*(x/t))^2/(t-j) ≤ 8*d^2/t := by
  have p : 0 < t-j := by linarith
  have q : |a-j*(x/t)| ≤ 2*d := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_of_nonneg pj]
    linarith only [ad,jd,mul_le_mul_of_nonneg_left xu pj]
  have z := pow_le_pow_left₀ (abs_nonneg _) q 2
  rw [sq_abs] at z
  rw [div_le_div_iff₀ p pt]
  linarith only [mul_le_mul_of_nonneg_right z pt.le,mul_le_mul_of_nonneg_right jt (sq_nonneg d)]

theorem child (pc : 0 ≤ C) (pt : 0 < t) (jt : 2*j ≤ t) (pj : 1 ≤ j)
    (jd : j ≤ D k) (ad : |a| ≤ D k) (xu : |x/t| ≤ 1) :
    let s := 1/√t
    let u := x/t
    let r := factor C u
    x-a+fee k C (x-a) (t-j) ≤ x+fee k C x t-(r*a+gain C s u j) := by
  intro s u r
  have p : 0 < t-j := by linarith
  have law : log (t-j) + 1/t ≤ log t := by
    have v := phase_payment (show (0:ℝ) < 1 by norm_num) p (by linarith : t-j+1 ≤ t)
    simp only [phase,div_one] at v
    linarith only [v]
  have kp : 0 ≤ K k := by unfold K; positivity
  have z := rest pt jt (zero_le_one.trans pj) jd ad xu
  have cost : K k*(1+log (t-j)) + (a-j*(x/t))^2/(t-j) ≤ K k*(1+log t) - 1/t := by
    have eq : K k*(1/t) = 1/t + 8*(D k:ℝ)^2/t := by unfold K; ring
    linarith only [mul_le_mul_of_nonneg_left law kp,z,eq]
  have eq : s^2 = 1/t := by unfold s; rw [div_pow,one_pow,sq_sqrt pt.le]
  unfold fee r factor gain
  rw [line pt (by linarith : j < t),eq]
  unfold u
  linarith only [mul_le_mul_of_nonneg_left cost pc]

theorem chart (pc : 1 ≤ C) (pt : 1 ≤ t) (pd : 0 < d)
    (small : fee k C x t ≤ 2*d*span x t) (lim : 4*d*((D k:ℝ)+1) ≤ 1/100) :
    Zone k C (4*d) (1/√t) (x/t) (fee k C x t/t) := by
  have q := zero_lt_one.trans_le pt
  have a := tiny pc pt small
  refine ⟨pc,by positivity,a.1,?_,lim⟩
  rw [abs_of_nonneg (div_nonneg (fee_nonneg k (zero_le_one.trans pc) x pt) q.le)]
  exact a.2.trans (mul_le_mul_of_nonneg_right (by linarith : 2*d ≤ 4*d)
    (by unfold slope; positivity))

theorem covers (pt : 0 < t) (lt : slope x t * ((D k:ℝ)+1) ≤ 1/100) :
    2*(D k:ℝ) ≤ t ∧ |x| ≤ t/2 ∧ 4*(D k:ℝ) < t := by
  have p := sqrt_pos.mpr pt
  have v := Nat.cast_nonneg (α:=ℝ) (D k)
  have m : 0 ≤ slope x t := by unfold slope; positivity
  have s : slope x t ≤ 1/100 := by
    linarith only [lt,mul_nonneg m v]
  have r : ((D k:ℝ)+1)/√t ≤ 1/100 := by
    rw [div_eq_mul_one_div,mul_comm]
    exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (abs_nonneg _))
      (by positivity : 0 ≤ (D k:ℝ)+1)).trans lt
  have a := (div_le_iff₀ p).mp r
  have z : 4*(D k:ℝ) < t := by nlinarith only [v,a,sq_sqrt pt.le,sq_nonneg (√t-1)]
  refine ⟨by linarith,?_,z⟩
  have b : |x/t| ≤ 1/2 := (le_add_of_nonneg_left (by positivity)).trans
    (s.trans (by norm_num))
  rw [abs_div,abs_of_pos pt] at b
  linarith only [(div_le_iff₀ pt).mp b]

#print axioms child
#print axioms covers
end
end DoubleSix.Heat.Warp
