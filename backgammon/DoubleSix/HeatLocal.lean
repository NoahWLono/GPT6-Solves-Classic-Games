import DoubleSix.GaussExpansion
import DoubleSix.HeatStencil
import DoubleSix.HeatRational

/-! Uniform central limit theorem for the full standard opening at
fixed cube cap, including cap one. The variance proxy is the unique
rational response to quadratic point payments. -/
namespace DoubleSix.Heat
open DoubleSix.Bell DoubleSix.Contest DoubleSix.Rational Real Set
noncomputable section

variable {k j : ℕ} {σ δ t s : ℝ} {h : 1 ≤ σ}

theorem identify (h : 1 ≤ σ) (p : Bool) (j : ℕ) (y s : ℝ) :
    approximation h j (z p j) y s = localPrize h s y (radiusTerm σ y s) p j := by
  unfold approximation localPrize test radiusTerm
  have pos : 0 < σ := by linarith
  cases p <;> simp only [z,if_true,Bool.false_eq_true,if_false] <;> field_simp <;> ring

theorem scale_ok (ts : ((2*D k:ℕ):ℝ) ≤ t) (dj : j ≤ D k) :
    0 < t ∧ (j:ℝ) < t ∧ 1/√t ≤ 1 ∧ (j:ℝ)*(1/√t)^2 ≤ 1/2 := by
  have h : (1:ℝ) < D k := by exact_mod_cast size k
  have e : (j:ℝ) ≤ D k := by exact_mod_cast dj
  push_cast at ts
  have p : 0 < t := by linarith
  refine ⟨p,by linarith,?_,?_⟩
  · rw [div_le_one (sqrt_pos.mpr p)]
    exact le_trans (by norm_num : (1:ℝ) ≤ √1) (sqrt_le_sqrt (by linarith))
  rw [div_pow,one_pow,sq_sqrt p.le,← mul_div_assoc,mul_one,div_le_div_iff₀ p (by norm_num)]
  linarith

theorem consistency (high : σ ≤ D k) (stable : Stable k σ δ) :
    ∃ C : ℝ, 0 ≤ C ∧ Local k h C (2*D k) := by
  obtain ⟨C,pc,expansion⟩ := Bell.expansion h (Nat.cast_nonneg (α:=ℝ) (D k))
  have pc' : 0 ≤ cost h k δ := by
    exact div_nonneg (mul_nonneg (budget_pos h).le (by positivity)) stable.1.le
  refine ⟨C+cost h k δ,add_nonneg pc pc',?_⟩
  intro x t ht
  let y := x/√t
  let s := 1/√t
  let w := radiusTerm σ y s
  have ps : 0 ≤ s := by unfold s; positivity
  change tail h y ≤ _
  rw [← neutral_prize stable ps y w]
  apply near
  intro p j _ dj
  obtain ⟨pt,jt,so,small⟩ := scale_ok ht dj
  have zd : |z p j| ≤ (D k:ℝ) := by
    cases p <;> simpa [z] using dj
  have e := expansion j (z p j) y s (Nat.cast_nonneg _) (by exact_mod_cast dj) zd ps so small
  rw [identify] at e
  have ay : along h j (z p j) y s = bundle h x t p j := by
    unfold along y s
    rw [at_score pt jt]
    rfl
  rw [ay] at e
  have gap : localPrize h s y w p j - bundle h x t p j ≤ C*s^3 :=
    (by rw [← neg_sub]; exact (neg_le_abs _).trans e)
  have diff : localPrize h s y (cut δ w) p j - localPrize h s y w p j ≤
      cost h k δ*s^3 := (le_abs_self _).trans (controlled high stable.1 ps p dj y)
  change localPrize h s y (cut δ w) p j ≤ bundle h x t p j + (C+cost h k δ)*s^3
  linarith only [gap,diff]

theorem central (k : ℕ) :
    ∃ σ : ℝ, ∃ h : 1 ≤ σ, σ ≤ D k ∧ RatValue σ ∧
      (∃ δ, Stable k σ δ) ∧ Normal k h := by
  obtain ⟨σ,δ,⟨h,high⟩,line⟩ := stable k
  obtain ⟨C,p,law⟩ := consistency (h:=h) high line
  exact ⟨σ,h,high,rational line,⟨δ,line⟩,uniform law p⟩

#print axioms consistency
#print axioms central
end
end DoubleSix.Heat
