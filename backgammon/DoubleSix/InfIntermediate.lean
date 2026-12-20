import DoubleSix.InfFractions
import Mathlib.Topology.Order.IntermediateValue

/-! Transfer the intermediate value property for a single polynomial.
Only the finitely many coefficients and two endpoints are involved. -/
namespace DoubleSix.Inf
noncomputable section
open Filter Hyperreal Polynomial

theorem equal {x y : ℕ → ℝ} :
    ofSeq x = ofSeq y ↔ ∀ᶠ n in hyperfilter ℕ, x n = y n := Germ.coe_eq

theorem smaller {x y : ℕ → ℝ} :
    ofSeq x ≤ ofSeq y ↔ ∀ᶠ n in hyperfilter ℕ, x n ≤ y n := Germ.coe_le

theorem raise (u : ℕ → ℝ) (k : ℕ) :
    ofSeq u ^ k = ofSeq (fun n => u n ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; rfl
  | succ k ih => simp only [pow_succ,ih]; rfl

variable {K : Type} [Field K]

theorem realize (f : K →+* ℝ*) (p : K[X]) :
    ∃ w : ℕ → ℝ → ℝ, (∀ n, Continuous (w n)) ∧
      ∀ y : ℕ → ℝ, eval₂ f (ofSeq y) p = ofSeq (fun n => w n (y n)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨u,cu,hu⟩ := hp
    obtain ⟨v,cv,hv⟩ := hq
    refine ⟨fun n t => u n t + v n t,fun n => (cu n).add (cv n),?_⟩
    intro y
    rw [eval₂_add,hu,hv]
    rfl
  | monomial n k =>
    obtain ⟨s,h⟩ := ofSeq_surjective (f k)
    refine ⟨fun i t => s i * t^n,fun _ => continuous_const.mul (continuous_id.pow _),?_⟩
    intro y
    rw [eval₂_monomial,← h,raise]
    rfl

theorem real_cross {a b : ℝ} (ab : a ≤ b) {f : ℝ → ℝ} (c : Continuous f)
    (cross : f a*f b<0) : ∃ x, a ≤ x ∧ x ≤ b ∧ f x=0 := by
  rcases (mul_neg_iff.mp cross) with ⟨ha,hb⟩|⟨ha,hb⟩
  · obtain ⟨x,⟨left,right⟩,eq⟩ := intermediate_value_Icc' ab c.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f b) (f a) from ⟨hb.le,ha.le⟩)
    exact ⟨x,left,right,eq⟩
  obtain ⟨x,⟨left,right⟩,eq⟩ := intermediate_value_Icc ab c.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f a) (f b) from ⟨ha.le,hb.le⟩)
  exact ⟨x,left,right,eq⟩

theorem hyper_cross {a b : ℝ} (ab : a ≤ b) (f : K →+* ℝ*) (p : K[X])
    (cross : eval₂ f (a:ℝ*) p * eval₂ f (b:ℝ*) p < 0) :
    ∃ y : ℝ*, (a:ℝ*) ≤ y ∧ y ≤ b ∧ eval₂ f y p = 0 := by
  classical
  obtain ⟨w,c,h⟩ := realize f p
  rw [show (a:ℝ*) = ofSeq (fun _ => a) by rfl, show (b:ℝ*) = ofSeq (fun _ => b) by rfl,
      h,h] at cross
  have ev : ∀ᶠ n in hyperfilter ℕ, w n a * w n b < 0 :=
    (ofSeq_lt_ofSeq (f:=fun n => w n a * w n b) (g:=fun _ => 0)).mp cross
  let y (n : ℕ) := if e : w n a*w n b < 0 then
    Classical.choose (real_cross ab (c n) e) else 0
  have ok : ∀ᶠ n in hyperfilter ℕ, a ≤ y n ∧ y n ≤ b ∧ w n (y n) = 0 := by
    filter_upwards [ev] with n e
    simp only [y,dif_pos e]
    exact Classical.choose_spec (real_cross ab (c n) e)
  refine ⟨ofSeq y,smaller.mpr (ok.mono fun _ z => z.1),
    smaller.mpr (ok.mono fun _ z => z.2.1),?_⟩
  rw [h]
  exact equal.mpr (ok.mono fun _ z => z.2.2)

#print axioms hyper_cross
end
end DoubleSix.Inf
