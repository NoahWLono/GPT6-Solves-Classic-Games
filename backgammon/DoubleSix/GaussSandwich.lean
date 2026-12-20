import DoubleSix.GaussDecay

/-! Exponential upper and lower estimates for the normalized tail.
These follow just from area comparisons, including at the origin. -/
namespace DoubleSix.Bell
open Real Set
noncomputable section
variable {σ x y : ℝ} (h : 1 ≤ σ)

theorem translate (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (kernel h).g (x+y) ≤ (kernel h).g x * (kernel h).g y := by
  unfold kernel
  dsimp only
  rw [← exp_add,exp_le_exp,← neg_add,← add_div]
  exact neg_le_neg (div_le_div_of_nonneg_right (by nlinarith) (by linarith))

theorem translated_area (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (kernel h).area (x+y) ≤ (kernel h).area x + (kernel h).g x * (kernel h).area y := by
  let K := kernel h
  have pos := K.pos x
  have u : K.Minor (fun t => (K.area (x+t) - K.area x)/K.g x) := by
    refine ⟨by simp,?_⟩
    intro a b ha hab
    dsimp only
    rw [← sub_le_iff_le_add',← sub_div,div_le_iff₀ pos]
    have e := K.upper (add_nonneg hx ha) (add_le_add_left hab x)
    have r : K.g (x+a) ≤ K.g x * K.g a := translate h hx ha
    linarith only [e,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hab)]
  have e := (div_le_iff₀ pos).mp (K.below hy u)
  change K.area (x+y) ≤ K.area x + K.g x * K.area y
  linarith only [e]

theorem tail_identity (hx : 0 ≤ x) :
    tail h x = coef h * (mass h - (kernel h).area x) := by
  have e : coef h * mass h = 1/2 := by
    have p := positive h
    unfold coef
    field_simp
    ring
  rw [tail,primitive,if_pos hx,mul_sub,e]

theorem tail_upper (hx : 0 ≤ x) :
    tail h x ≤ exp (-(x^2/(2*σ)))/2 := by
  let K := kernel h
  have m : mass h ≤ K.area x + K.g x * mass h := by
    apply csSup_le (show (levels h).Nonempty from ⟨_,0,mem_Ici.mpr le_rfl,rfl⟩)
    rintro _ ⟨t,ht,rfl⟩
    have p : 0 ≤ t := ht
    change K.area t ≤ _
    refine (K.increasing p (le_add_of_nonneg_left hx)).trans ((translated_area h hx p).trans ?_)
    exact add_le_add_left (mul_le_mul_of_nonneg_left (full h p) (K.pos x).le) _
  change tail h x ≤ K.g x / 2
  rw [tail_identity h hx]
  have a := (sub_le_iff_le_add').mpr m
  refine (mul_le_mul_of_nonneg_left a (coef_pos h).le).trans_eq ?_
  have p := positive h
  unfold coef
  field_simp
  ring

theorem tail_lower (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y*density h (x+y) ≤ tail h x := by
  have e := ((kernel h).lower hx (le_add_of_nonneg_right hy)).trans (full h (add_nonneg hx hy))
  rw [add_sub_cancel_left] at e
  rw [tail_identity h hx,density,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (le_sub_iff_add_le'.mpr e) (coef_pos h).le

#print axioms tail_upper
#print axioms tail_lower
end
end DoubleSix.Bell
