import DoubleSix.InfIntermediate
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Algebraic.Defs

/-! Over a characteristic-zero field it suffices to preserve a
single simple root. A minimum-degree relation divides all the rest. -/
namespace DoubleSix.Inf
noncomputable section
open Polynomial
variable {K : Type} [Field K] [CharZero K] (e : K →+* ℝ) (x : ℝ)

theorem minimal (exists_root : ∃ p : K[X], p ≠ 0 ∧ eval₂ e x p=0) :
    ∃ p : K[X], eval₂ e x p=0 ∧ eval₂ e x p.derivative ≠ 0 ∧
      ∀ q, eval₂ e x q=0 → p ∣ q := by
  classical
  let P (n : Nat) := ∃ p : K[X], p ≠ 0 ∧ eval₂ e x p=0 ∧ p.natDegree=n
  have ex : ∃ n, P n := by
    obtain ⟨p,h,v⟩ := exists_root
    exact ⟨_,p,h,v,rfl⟩
  obtain ⟨p,hp,root,deg⟩ := Nat.find_spec ex
  have small (q : K[X]) (dq : q.natDegree<p.natDegree) (z : eval₂ e x q=0) : q=0 := by
    by_contra h
    exact Nat.find_min ex (dq.trans_eq deg) ⟨q,h,z,rfl⟩
  have nonconst : ∀ k, p ≠ C k := by
    rintro k g
    rw [g,eval₂_C] at root
    have zero : k=0 := e.injective (root.trans (map_zero e).symm)
    exact hp (by rw [g,zero,map_zero])
  have dp : p.natDegree ≠ 0 := fun c => nonconst _ (eq_C_of_natDegree_eq_zero c)
  refine ⟨p,root,?_,?_⟩
  · intro h
    have zero := small _ (natDegree_derivative_lt dp) h
    exact nonconst _ (eq_C_of_derivative_eq_zero zero)
  intro q vanishes
  let m := p * C p.leadingCoeff⁻¹
  have mon : m.Monic :=
    monic_mul_C_of_leadingCoeff_mul_eq_one (mul_inv_cancel₀ (leadingCoeff_ne_zero.mpr hp))
  have zm : eval₂ e x m=0 := by rw [show m = _ from rfl,eval₂_mul,root,zero_mul]
  have ne : m ≠ 1 := by
    intro eq
    rw [eq,eval₂_one] at zm
    exact one_ne_zero zm
  have sz := (natDegree_modByMonic_lt q mon ne).trans_le (natDegree_mul_C_le _ _)
  have div := modByMonic_add_div q mon
  have van : eval₂ e x (q %ₘ m) = 0 := by
    have g := congrArg (eval₂ e x) div
    rw [eval₂_add,eval₂_mul,zm,zero_mul,add_zero,vanishes] at g
    exact g
  rw [small _ sz van,zero_add] at div
  exact ⟨C p.leadingCoeff⁻¹ * (q /ₘ m), by rw [← mul_assoc]; exact div.symm⟩

#print axioms minimal
end
end DoubleSix.Inf
