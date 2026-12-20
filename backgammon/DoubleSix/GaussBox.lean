import DoubleSix.GaussGrowth
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FinCases

/-! The parameters y/b and s*b stay bounded as b tends to
infinity. After dividing by b^2 and by the initial density,
the third derivative is continuous even at 1/b = 0. -/
namespace DoubleSix.Bell
open Real Set
noncomputable section

def diffSq (j z r s q : ℝ) := r^2*(j*q^2-2*z*q+z^2*s^2)

def divided (e j z r s q w v : ℝ) :=
  let x := (v-z*s*w)*r
  let a := -z*r+(j*r^2)*((q-z*s^2)*r)
  let m := -2*z*j*s*r^3*w + (j*r^2+3*j^2*s^2*r^4)*x
  let n := (-3*z*j*r^3 - 9*z*j^2*s^2*r^5)*w^2 + (9*j^2*s*r^4 + 15*j^3*s^3*r^6)*x*w
  (e*w^2-e^2*x^2)*a^3 + 3*e*x*a*m - n

theorem divided_eq (e j z r s y w : ℝ) :
    divided e j z r s (s*y) w (w*y) =
      w^2*shape e ⟨j,z,r,s,(y-z*s)*r⟩ := by
  let a := (y-z*s)*r
  have e₁ : (w*y-z*s*w)*r = w*a := by unfold a; ring
  have e₂ : (s*y-z*s^2)*r = s*a := by unfold a; ring
  unfold divided
  rw [e₁,e₂]
  change _ = w^2*polynomial e a (v₁ j z r s a) (v₂ j z r s a) (v₃ j z r s a)
  simp only [polynomial,v₁,v₂,v₃]
  ring

theorem diff_eq (j z r s y : ℝ) (eq : r^2*(1-j*s^2) = 1) :
    diffSq j z r s (s*y) = ((y-z*s)*r)^2 - y^2 := by
  unfold diffSq
  linarith only [congrArg (fun u : ℝ => u*y^2) eq]

def ratio (σ j z r s q w v : ℝ) :=
  exp (-(diffSq j z r s q / (2*σ))) * divided (1/σ) j z r s q w v

theorem cube_bound (D : ℝ) (p : 2 ≤ D) (g : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
    (cont : Continuous (fun a : Fin 7 → ℝ => g (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j z r s q w v : ℝ, |j| ≤ D → |z| ≤ D → |r| ≤ 2 → |s| ≤ 1 →
      |q| ≤ 1 → |w| ≤ 1 → |v| ≤ 1 → |g j z r s q w v| ≤ C := by
  let f := fun a : Fin 7 → ℝ => |g (a 0) (a 1) (a 2) (a 3) (a 4) (a 5) (a 6)|
  let lo : Fin 7 → ℝ := fun _ => -D
  let hi : Fin 7 → ℝ := fun _ => D
  have ne : (Icc lo hi).Nonempty := ⟨lo,le_rfl,fun i => show -D ≤ D by linarith⟩
  have c : Continuous f := cont.abs
  obtain ⟨x,_,top⟩ := (isCompact_Icc (a:=lo) (b:=hi)).exists_isMaxOn ne c.continuousOn
  refine ⟨f x,abs_nonneg _,?_⟩
  intro j z r s q w v pj pz pr ps pq pw pv
  let a : Fin 7 → ℝ := ![j,z,r,s,q,w,v]
  have e : ∀ i, |a i| ≤ D := by
    intro i
    have h : (1:ℝ) ≤ D := by linarith
    fin_cases i
    · exact pj
    · exact pz
    · exact pr.trans p
    · exact ps.trans h
    · exact pq.trans h
    · exact pw.trans h
    · exact pv.trans h
  have m : a ∈ Icc lo hi := ⟨fun i => (abs_le.mp (e i)).1,fun i => (abs_le.mp (e i)).2⟩
  exact top m

set_option maxHeartbeats 500000 in
theorem box (σ D : ℝ) (p : 2 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j z r s q w v : ℝ, |j| ≤ D → |z| ≤ D → |r| ≤ 2 → |s| ≤ 1 →
      |q| ≤ 1 → |w| ≤ 1 → |v| ≤ 1 → |ratio σ j z r s q w v| ≤ C := by
  apply cube_bound D p (ratio σ)
  unfold ratio diffSq divided
  fun_prop

#print axioms box
end
end DoubleSix.Bell
