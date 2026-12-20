import DoubleSix.HeatRate
import DoubleSix.GaussLimit

/-! Moderate deviations on every sublinear path outside the central
window. The exponential cost per squared normalized deficit tends to
one half of the reciprocal of the rational coefficient. -/
namespace DoubleSix.Heat
open DoubleSix.Bell DoubleSix.Rational DoubleSix.Contest Real Filter Topology
noncomputable section

variable {σ A y : ℝ} {h : 1 ≤ σ} {k n m : ℕ}

def stretch (k : ℕ) := 4*scale k

theorem stretch_one (k : ℕ) : 1 ≤ stretch k := by
  unfold stretch scale
  linarith only [Nat.cast_nonneg (α:=ℝ) (D k)]

theorem stretch_error (k : ℕ) (y : ℝ) :
    tolerance k (stretch k*y) ≤ exp (-(4*y^2)) := by
  have p := scale_pos k
  have l : 1 ≤ scale k := by unfold scale; linarith only [Nat.cast_nonneg (α:=ℝ) (D k)]
  rw [tolerance,stretch,exp_le_exp,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right l (mul_nonneg p.le (sq_nonneg y)),
    mul_nonneg p.le (sq_nonneg y)]

def deficit (n m : ℕ) := ((n:ℝ)-m)/√(time n m)
def fraction (n m : ℕ) := ((n:ℝ)-m)/time n m
def priceScale (k : ℕ) (A : ℝ) := A*(stretch k)^2

theorem compare_speed (law : Band k h A) (pa : 1 ≤ A)
    (hn : 0 < n) (hm : 0 < m) (py : 2 ≤ deficit n m)
    (large : 2 ≤ coef h*(1+2*(deficit n m)^2))
    (small : slack (priceScale k A) (fraction n m) ≤ 1/2) :
    Speed h (deficit n m) (slack (priceScale k A) (fraction n m)) (F k n m) := by
  let x := (n:ℝ)-m
  let t := time n m
  let y := deficit n m
  let B := priceScale k A
  let d := slack B (fraction n m)
  have p : 0 < t := by unfold t time; positivity
  have q : 0 < y := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) py
  have r : 0 < x := by
    have a : 0 < x/√t := q
    simpa using (lt_div_iff₀ (sqrt_pos.mpr p)).mp a
  have g : x ≤ t := by unfold x t time; linarith only [Nat.cast_nonneg (α:=ℝ) m]
  have b : 1 ≤ B := one_le_mul_of_one_le_of_one_le pa (by nlinarith [stretch_one k])
  have dp : 0 ≤ d := by
    have u := zero_lt_one.trans_le b
    unfold d slack
    positivity
  obtain ⟨mt,ad⟩ := phase_control b p r g small
  have pb : 1 ≤ stretch k*y :=
    one_le_mul_of_one_le_of_one_le (stretch_one k) ((by norm_num : (1:ℝ) ≤ 2).trans py)
  have e : A*(stretch k*y)^2 = B*y^2 := by unfold B priceScale; ring
  have m0 : A*(stretch k*y)^2 ≤ time n m := e.le.trans mt
  have a := law _ pb n m hn hm m0
  dsimp only at a
  rw [e] at a
  obtain ⟨l,u⟩ := a
  unfold U at l u
  rw [add_div] at l
  rw [sub_div ((n:ℝ)-m)] at u
  exact speed py dp small large (stretch_error k y) ad l u

def Moderate (k : ℕ) (σ : ℝ) :=
  ∀ n m : ℕ → ℕ, (∀ᶠ i in atTop, 0 < n i ∧ 0 < m i) →
    Tendsto (fun i => deficit (n i) (m i)) atTop atTop →
    Tendsto (fun i => fraction (n i) (m i)) atTop (𝓝 0) →
    Tendsto (fun i => -log (F k (n i) (m i))/(deficit (n i) (m i))^2)
      atTop (𝓝 (1/(2*σ)))

theorem moderate (law : Band k h A) (pa : 1 ≤ A) : Moderate k σ := by
  intro n m live high small
  refine apply_speed (h:=h) (priceScale k A) ?_ high small
  filter_upwards [live] with i p
  exact compare_speed law pa p.1 p.2

theorem full (k : ℕ) :
    ∃ σ : ℝ, ∃ h : 1 ≤ σ, σ ≤ D k ∧ RatValue σ ∧ (∃ δ, Stable k σ δ) ∧
      Normal k h ∧ Quantitative k h ∧ Moderate k σ := by
  obtain ⟨σ,h,high,rat,good,g,q,A,p,law⟩ := normal_rate k
  exact ⟨σ,h,high,rat,good,g,q,moderate law p⟩

#print axioms full
end
end DoubleSix.Heat
