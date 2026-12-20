import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A support function of lines with slopes between zero and one
and nonpositive intercepts. Enlarge the family to all such lines
below the same surface. No compactness or differentiability is assumed. -/
namespace DoubleSix.Surface
noncomputable section

structure Family where
  accepts : ℝ → ℝ → Prop
  flat : accepts 0 0
  box : ∀ {a b}, accepts a b → 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b

def line (a b x y : ℝ) := a*x-b*y
def awards (f : Family) (x y : ℝ) :=
  {z : ℝ | ∃ a b, f.accepts a b ∧ z = line a b x y}
def support (f : Family) (x y : ℝ) := sSup (awards f x y)

structure Face (f : Family) (a b : ℝ) : Prop where
  nonneg : 0 ≤ a
  bound : a ≤ 1
  cost : 0 ≤ b
  price : ∀ x y, 0 ≤ x → 0 ≤ y → line a b x y ≤ support f x y

variable {f : Family} {x y z a b c d q : ℝ}

theorem contains (f : Family) (x y : ℝ) : 0 ∈ awards f x y :=
  ⟨0,0,f.flat,by simp [line]⟩

theorem cap (px : 0 ≤ x) (py : 0 ≤ y) (aa : a ≤ 1) (bb : 0 ≤ b) :
    line a b x y ≤ x :=
  (sub_le_self _ (mul_nonneg bb py)).trans (mul_le_of_le_one_left px aa)

theorem limited (f : Family) (px : 0 ≤ x) (py : 0 ≤ y) : BddAbove (awards f x y) := by
  refine ⟨x,?_⟩
  rintro _ ⟨_,_,ok,rfl⟩
  exact cap px py (f.box ok).2.1 (f.box ok).2.2

theorem maximal (bound : ∀ a b, f.accepts a b → line a b x y ≤ z) :
    support f x y ≤ z := by
  apply csSup_le ⟨0,contains f x y⟩
  rintro _ ⟨a,b,ok,rfl⟩
  exact bound a b ok

theorem face (ok : f.accepts a b) : Face f a b := by
  obtain ⟨pa,top,pb⟩ := f.box ok
  exact ⟨pa,top,pb,fun _ _ px py => le_csSup (limited f px py) ⟨a,b,ok,rfl⟩⟩

theorem nn (f : Family) (px : 0 ≤ x) (py : 0 ≤ y) : 0 ≤ support f x y :=
  le_csSup (limited f px py) (contains f x y)

theorem top (f : Family) (px : 0 ≤ x) (py : 0 ≤ y) : support f x y ≤ x :=
  maximal fun _ _ ok => cap px py (f.box ok).2.1 (f.box ok).2.2

theorem Face.mid (u : Face f a b) (v : Face f c d) : Face f ((a+c)/2) ((b+d)/2) := by
  refine ⟨by linarith only [u.nonneg,v.nonneg],by linarith only [u.bound,v.bound],
    by linarith only [u.cost,v.cost],?_⟩
  intro i j ip jp
  have l := u.price i j ip jp
  have r := v.price i j ip jp
  unfold line at *
  linarith only [l,r]

theorem homogeneous (f : Family) (px : 0 ≤ x) (py : 0 ≤ y) (pq : 0 ≤ q) :
    support f (x*q) (y*q) = support f x y * q := by
  rcases eq_or_lt_of_le pq with he|pos
  · subst q
    rw [mul_zero,mul_zero,mul_zero]
    exact (top f le_rfl le_rfl).antisymm (nn f le_rfl le_rfl)
  apply le_antisymm
  · refine maximal fun a b ok => ?_
    have w := mul_le_mul_of_nonneg_right ((face ok).price x y px py) pq
    unfold line at *
    linarith only [w]
  refine (le_div_iff₀ pos).mp (maximal ?_)
  intro a b ok
  apply (le_div_iff₀ pos).mpr
  have h := (face ok).price _ _ (mul_nonneg px pq) (mul_nonneg py pq)
  unfold line at *
  linarith only [h]

theorem order (f : Family) (py : 0 ≤ y) (pz : 0 ≤ z) (le : x ≤ z) :
    support f x y ≤ support f z y := by
  apply maximal
  intro a b ok
  exact (sub_le_sub_right (mul_le_mul_of_nonneg_left le (f.box ok).1) _).trans
    ((face ok).price z y pz py)

theorem unit_lipschitz (f : Family) (px : 0 ≤ x) (py : 0 ≤ y) (le : x ≤ z) :
    support f z y ≤ support f x y + (z-x) := by
  apply maximal
  intro a b ok
  have q := (face ok).price x y px py
  have t := mul_le_of_le_one_left (sub_nonneg.mpr le) (f.box ok).2.1
  unfold line at *
  linarith only [q,t]

theorem subadditive (f : Family) (px : 0 ≤ x) (py : 0 ≤ y) (pc : 0 ≤ c) (pd : 0 ≤ d) :
    support f (x+c) (y+d) ≤ support f x y + support f c d := by
  apply maximal
  intro a b ok
  have h := (face ok).price x y px py
  have g := (face ok).price c d pc pd
  unfold line at *
  linarith only [h,g]

#print axioms homogeneous
#print axioms unit_lipschitz
#print axioms subadditive
end
end DoubleSix.Surface
