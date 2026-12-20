import DoubleSix.InfGraph
import Mathlib.Algebra.Polynomial.Eval.Defs

/-! Adjoin an element together with a proposed image by using
fractions of pairs of polynomial evaluations. -/
namespace DoubleSix.Inf
noncomputable section
open Hyperreal Polynomial

theorem zero_st : IsSt (0:ℝ*) 0 := isSt_refl_real 0
theorem one_st : IsSt (1:ℝ*) 1 := isSt_refl_real 1

theorem away {x : ℝ} {u : ℝ*} (h : IsSt u x) (p : x ≠ 0) : u ≠ 0 := by
  intro e
  subst u
  exact p (h.unique zero_st)

def ordinary : ℝ →+* ℝ* where
  toFun := ofReal
  map_zero' := coe_zero
  map_one' := coe_one
  map_add' := coe_add
  map_mul' := coe_mul

theorem rat_st (q : ℚ) : IsSt (q:ℝ*) (q:ℝ) := by
  rw [← map_ratCast ordinary]
  exact isSt_refl_real _

section Fraction
variable {A : Type} [CommRing A] (e : A →+* ℝ) (f : A →+* ℝ*)

def graph : Graph :=
  {z | ∃ p q : A, e q ≠ 0 ∧ z.1 = e p / e q ∧ z.2 = f p / f q}

theorem graph_mem (p : A) : (e p,f p) ∈ graph e f :=
  ⟨p,1,by simp,by simp,by simp⟩

theorem graph_good (near : ∀ p, IsSt (f p) (e p))
    (root : ∀ p, e p = 0 → f p = 0) : Good (graph e f) := by
  have nz (q : A) (h : e q ≠ 0) : f q ≠ 0 := away (near q) h
  have eq (p q : A) (h : e q ≠ 0) (z : (0:ℝ) = e p / e q) : f p = 0 :=
    root p ((div_eq_zero_iff.mp z.symm).resolve_right h)
  constructor
  · simpa only [map_zero] using graph_mem e f 0
  · simpa only [map_one] using graph_mem e f 1
  · rintro x u y v ⟨p,q,h,(hp : x=_),(hq : u=_)⟩ ⟨r,s,k,(hr : y=_),(hs : v=_)⟩
    subst x u y v
    refine ⟨p*s+q*r,q*s,by simpa using mul_ne_zero h k,?_,?_⟩
    · simp only [map_add,map_mul]
      exact div_add_div _ _ h k
    simp only [map_add,map_mul]
    exact div_add_div _ _ (nz _ h) (nz _ k)
  · rintro x u ⟨p,q,h,(hp : x=_),(hq : u=_)⟩
    subst x u
    exact ⟨-p,q,h,by simp [neg_div],by simp [neg_div]⟩
  · rintro x u y v ⟨p,q,h,(hp : x=_),(hq : u=_)⟩ ⟨r,s,k,(hr : y=_),(hs : v=_)⟩
    subst x u y v
    exact ⟨p*r,q*s,by simpa using mul_ne_zero h k,by simp [div_mul_div_comm],
      by simp [div_mul_div_comm]⟩
  · rintro x u ⟨p,q,h,(hp : x=_),(hq : u=_)⟩
    subst x u
    by_cases z : e p=0
    · simpa only [z,root _ z,map_zero,zero_div,inv_zero] using graph_mem e f 0
    exact ⟨q,p,z,inv_div _ _,inv_div _ _⟩
  · rintro x u ⟨p,q,h,(hp : x=_),(hq : u=_)⟩
    subst x u
    have hi : ¬Infinitesimal (f q) := fun g => h ((near q).unique g)
    rw [div_eq_mul_inv,div_eq_mul_inv]
    exact (near p).mul ((near q).inv hi)
  rintro u ⟨p,q,h,(hp : 0=_),(hq : u=_)⟩
  rw [hq,eq p q h hp,zero_div]
end Fraction

theorem st_pow {x : ℝ} {u : ℝ*} (h : IsSt u x) (n : Nat) : IsSt (u^n) (x^n) := by
  induction n with
  | zero => simpa only [pow_zero] using one_st
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul h

theorem matching {K : Type} [Field K] {x : ℝ} {u : ℝ*}
    {e : K →+* ℝ} {f : K →+* ℝ*} (near : ∀ k, IsSt (f k) (e k)) (h : IsSt u x) (p : K[X]) :
    IsSt (eval₂ f u p) (eval₂ e x p) := by
  induction p using Polynomial.induction_on' with
  | add a b i j => rw [eval₂_add,eval₂_add]; exact i.add j
  | monomial n k =>
    rw [eval₂_monomial,eval₂_monomial]
    exact (near _).mul (st_pow h _)

#print axioms graph_good
end
end DoubleSix.Inf
