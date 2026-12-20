import DoubleSix.GaussMass

/-! Uniform bounds, reflection and one-sided saturation for the
upper tail of the centred Gaussian of variance σ ≥ 1. -/
namespace DoubleSix.Bell
open Set Real Filter Topology
noncomputable section

variable {σ : ℝ} (h : 1 ≤ σ) {x y : ℝ}

def primitive (h : 1 ≤ σ) (x : ℝ) :=
  if 0 ≤ x then (kernel h).area x else -(kernel h).area (-x)

theorem odd (x : ℝ) : primitive h (-x) = -primitive h x := by
  rcases lt_trichotomy x 0 with l|rfl|r
  · simp [primitive,not_le_of_gt l,l.le]
  · simp [primitive,Kernel.zero]
  simp [primitive,not_le_of_gt r,r.le]

theorem small {x : ℝ} (hx : 0 ≤ x) : (kernel h).area x ≤ x := by
  have a := (kernel h).upper le_rfl hx
  rw [Kernel.zero,sub_zero,zero_add] at a
  exact a.trans (mul_le_of_le_one_right hx (top h 0))

theorem diff_pos (hx : 0 ≤ x) (xy : x ≤ y) :
    0 ≤ primitive h y - primitive h x ∧ primitive h y - primitive h x ≤ y-x := by
  simp only [primitive,if_pos hx,if_pos (hx.trans xy)]
  exact ⟨sub_nonneg.mpr ((kernel h).increasing hx xy),
    by linarith only [(kernel h).upper hx xy,
      mul_le_of_le_one_right (sub_nonneg.mpr xy) (top h x)]⟩

theorem diff (xy : x ≤ y) :
    0 ≤ primitive h y - primitive h x ∧ primitive h y - primitive h x ≤ y-x := by
  by_cases hx : 0 ≤ x
  · exact diff_pos h hx xy
  by_cases hy : 0 ≤ y
  · have a := neg_nonneg.mpr (le_of_not_ge hx)
    simp only [primitive,if_neg hx,if_pos hy]
    constructor
    · linarith only [(kernel h).nonneg a,(kernel h).nonneg hy]
    linarith only [small h a,small h hy]
  have e := diff_pos h (neg_nonneg.mpr (le_of_not_ge hy)) (neg_le_neg xy)
  rw [odd,odd] at e
  constructor <;> linarith only [e.1,e.2]

def coef (h : 1 ≤ σ) := 1/(2*mass h)
def tail (h : 1 ≤ σ) (x : ℝ) := 1/2 - coef h * primitive h x

theorem coef_pos : 0 < coef h :=
  one_div_pos.mpr (mul_pos (by norm_num) (positive h))

theorem flip (x : ℝ) : tail h x + tail h (-x) = 1 := by
  rw [tail,tail,odd]
  ring

theorem nonneg (x : ℝ) : 0 ≤ tail h x := by
  have u : primitive h x ≤ mass h := by
    unfold primitive
    split
    · exact full h (by assumption)
    next e =>
      exact (neg_nonpos.mpr ((kernel h).nonneg (neg_nonneg.mpr (le_of_not_ge e)))).trans
        (positive h).le
  have f : coef h * mass h = 1/2 := by
    have v := positive h
    unfold coef
    field_simp
    ring
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left u (coef_pos h).le).trans f.le)

theorem one (x : ℝ) : tail h x ≤ 1 := by linarith only [nonneg h (-x),flip h x]

theorem lip (xy : x ≤ y) : tail h x ≤ tail h y + coef h * (y-x) := by
  have e := mul_le_mul_of_nonneg_left (diff h xy).2 (coef_pos h).le
  unfold tail
  linarith only [e]

theorem down : Antitone (tail h) := fun _ _ e => sub_le_sub_left
  (mul_le_mul_of_nonneg_left (sub_nonneg.mp (diff h e).1) (coef_pos h).le) _

theorem decays : Tendsto (tail h) atTop (𝓝 0) := by
  have l : Tendsto (primitive h) atTop (𝓝 (mass h)) := by
    apply (limit h).congr'
    filter_upwards [eventually_ge_atTop (0:ℝ)] with x hx
    simp [primitive,hx]
  have e := tendsto_const_nhds (x:=(1/2:ℝ)) |>.sub (l.const_mul (coef h))
  have z : 1/2 - coef h * mass h = 0 := by
    have v := positive h
    unfold coef
    field_simp
  rwa [z] at e

#print axioms decays
#print axioms lip
end
end DoubleSix.Bell
