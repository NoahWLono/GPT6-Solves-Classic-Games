import DoubleSix.InfMinimal
import Mathlib.Tactic.Linarith

/-! An isolated real simple root persists under infinitesimal
changes in the coefficients, with exactly the same standard part. -/
namespace DoubleSix.Inf
noncomputable section
open Polynomial Hyperreal Filter Topology

theorem cont (p : ℝ[X]) : Continuous (fun u : ℝ => p.eval u) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval_add] using hp.add hq
  | monomial n x =>
    simp only [eval_monomial]
    exact continuous_const.mul (continuous_id.pow n)

theorem bracket {p : ℝ[X]} {x : ℝ} (z : p.eval x = 0) (nz : p.derivative.eval x ≠ 0) :
    ∃ a b : ℝ, a ≤ b ∧ p.eval a * p.eval b < 0 ∧
    ∀ y, a ≤ y → y ≤ b → p.eval y = 0 → y = x := by
  obtain ⟨q,rfl⟩ := dvd_iff_isRoot.mpr z
  have n : q.eval x ≠ 0 := by simpa [derivative_mul] using nz
  have ne : 0 < |q.eval x| := abs_pos.mpr n
  obtain ⟨r,hr,ok⟩ := Metric.continuousAt_iff.mp (cont q).continuousAt _ ne
  let a := x - r/2
  let b := x + r/2
  have lo : a < x := by unfold a; linarith
  have hi : x < b := by unfold b; linarith
  have small (y : ℝ) (ay : a ≤ y) (yb : y ≤ b) :
      -|q.eval x| < q.eval y - q.eval x ∧ q.eval y - q.eval x < |q.eval x| := by
    have d : dist y x < r := by rw [Real.dist_eq,abs_lt]; unfold a b at *; constructor <;> linarith
    simpa only [Real.dist_eq,abs_lt] using ok d
  have same (y : ℝ) (ay : a ≤ y) (yb : y ≤ b) :
      (0 < q.eval x → 0 < q.eval y) ∧ (q.eval x < 0 → q.eval y < 0) := by
    obtain ⟨one,two⟩ := small y ay yb
    constructor
    · intro h
      rw [abs_of_pos h] at one
      linarith only [one]
    intro h
    rw [abs_of_neg h] at two
    linarith only [two]
  have ab := (lo.trans hi).le
  refine ⟨a,b,ab,?_,?_⟩
  · have prod : 0 < q.eval a * q.eval b := by
      rcases lt_or_gt_of_ne n with h|h
      · exact mul_pos_of_neg_of_neg ((same _ le_rfl ab).2 h) ((same _ ab le_rfl).2 h)
      exact mul_pos ((same _ le_rfl ab).1 h) ((same _ ab le_rfl).1 h)
    simp only [eval_mul,eval_sub,eval_X,eval_C]
    rw [mul_mul_mul_comm]
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (sub_neg.mpr lo) (sub_pos.mpr hi)) prod
  intro y ay yb root
  have w := same y ay yb
  have nonzero : q.eval y ≠ 0 := by
    rcases lt_or_gt_of_ne n with h|h
    · exact (w.2 h).ne
    exact (w.1 h).ne'
  simp only [eval_mul,eval_sub,eval_X,eval_C] at root
  exact sub_eq_zero.mp ((mul_eq_zero.mp root).resolve_right nonzero)

variable {K : Type} [Field K] {e : K →+* ℝ} {f : K →+* ℝ*}

theorem nearby (near : ∀ k, IsSt (f k) (e k))
    {p : K[X]} {x : ℝ} (z : eval₂ e x p = 0) (nz : eval₂ e x p.derivative ≠ 0) :
    ∃ y : ℝ*, IsSt y x ∧ eval₂ f y p = 0 := by
  rw [eval₂_eq_eval_map] at z
  rw [eval₂_eq_eval_map,← derivative_map] at nz
  obtain ⟨a,b,ab,cross,uniq⟩ := bracket z nz
  rw [← eval₂_eq_eval_map,← eval₂_eq_eval_map] at cross
  have neg := ((matching near (isSt_refl_real a) p).mul
    (matching near (isSt_refl_real b) p)).lt zero_st cross
  obtain ⟨y,l,h,root⟩ := hyper_cross ab f p neg
  have finite : ¬Hyperreal.Infinite y := by
    apply not_infinite_iff_exist_lt_gt.mpr
    exact ⟨a-1,b+1,lt_of_lt_of_le (coe_lt_coe.mpr (sub_lt_self _ zero_lt_one)) l,
      lt_of_le_of_lt h (coe_lt_coe.mpr (lt_add_one _))⟩
  obtain ⟨s,st⟩ := exists_st_of_not_infinite finite
  have got := matching near st p
  rw [root,eval₂_eq_eval_map] at got
  have eq := uniq s ((isSt_refl_real _).le st l) (st.le (isSt_refl_real _) h) (got.unique zero_st)
  exact ⟨y,eq ▸ st,root⟩

#print axioms nearby
end
end DoubleSix.Inf
