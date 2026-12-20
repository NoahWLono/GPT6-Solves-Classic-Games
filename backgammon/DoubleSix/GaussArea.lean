import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! An elementary construction of the primitive of a decreasing
positive density on a half-line. Only the order completeness of the
reals is needed for the construction and its increment bounds. -/
namespace DoubleSix.Bell
open Set Real
noncomputable section

structure Kernel where
  g : ℝ → ℝ
  pos : ∀ x, 0 < g x
  down : ∀ {a b}, 0 ≤ a → a ≤ b → g b ≤ g a

namespace Kernel
variable (K : Kernel) {x y : ℝ}

def Minor (f : ℝ → ℝ) : Prop := f 0 = 0 ∧ ∀ a b, 0 ≤ a → a ≤ b →
    f b ≤ f a + (b-a)*K.g a
def profits (x : ℝ) := {z | ∃ f, K.Minor f ∧ f x = z}
def area (x : ℝ) := sSup (K.profits x)

theorem available (x : ℝ) : (K.profits x).Nonempty :=
  ⟨0,fun _ => 0,⟨rfl,fun _ _ _ ab =>
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ab) (K.pos _).le)⟩,rfl⟩

theorem bounded (hx : 0 ≤ x) : BddAbove (K.profits x) := by
  refine ⟨x*K.g 0,?_⟩
  rintro _ ⟨f,g,rfl⟩
  simpa only [g.1,sub_zero,zero_add] using g.2 0 x le_rfl hx

theorem below (hx : 0 ≤ x) {f} (h : K.Minor f) : f x ≤ K.area x :=
  le_csSup (K.bounded hx) ⟨f,h,rfl⟩

theorem above {b : ℝ} (h : ∀ f, K.Minor f → f x ≤ b) : K.area x ≤ b := by
  refine csSup_le (K.available x) ?_
  rintro _ ⟨f,g,rfl⟩
  exact h f g

theorem nonneg (hx : 0 ≤ x) : 0 ≤ K.area x :=
  K.below hx (f:=fun _ => 0) ⟨rfl,fun _ _ _ ab =>
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ab) (K.pos _).le)⟩

theorem zero : K.area 0 = 0 :=
  le_antisymm (K.above fun _ h => h.1.le) (K.nonneg le_rfl)

theorem upper (hx : 0 ≤ x) (hxy : x ≤ y) :
    K.area y ≤ K.area x + (y-x)*K.g x :=
  K.above fun _ h => (h.2 x y hx hxy).trans (add_le_add_right (K.below hx h) _)

theorem extend {f : ℝ → ℝ} (h : K.Minor f) (hx : 0 ≤ x) (hxy : x ≤ y) :
    K.Minor (fun t => f (min t x) + (min (max t x) y - x) * K.g y) := by
  refine ⟨by simp [min_eq_left hx,max_eq_right hx,min_eq_left hxy,h.1],?_⟩
  intro a b ha ab
  dsimp only
  have hb := ha.trans ab
  have g := K.pos y
  by_cases e : b ≤ x
  · have ax := ab.trans e
    simpa only [min_eq_left ax,min_eq_left e,max_eq_right ax,max_eq_right e,
      min_eq_left hxy,sub_self,zero_mul,add_zero] using h.2 a b ha ab
  have xb := le_of_not_ge e
  rw [min_eq_right xb,max_eq_left xb]
  by_cases ax : a ≤ x
  · rw [min_eq_left ax,max_eq_right ax,min_eq_left hxy,sub_self,zero_mul,add_zero]
    have r := mul_le_mul_of_nonneg_left (K.down ha (ax.trans hxy)) (sub_nonneg.mpr xb)
    have p := mul_le_mul_of_nonneg_right
      (sub_le_sub_left (min_le_left b y) x) g.le
    linarith only [h.2 a x ha ax,r,p]
  have xa := le_of_not_ge ax
  rw [min_eq_right xa,max_eq_left xa]
  by_cases ay : a ≤ y
  · rw [min_eq_left ay]
    have r := mul_le_mul_of_nonneg_left (K.down ha ay) (sub_nonneg.mpr ab)
    have p := mul_le_mul_of_nonneg_right (min_le_left b y) g.le
    linarith only [p,r]
  have ya := le_of_not_ge ay
  rw [min_eq_right ya,min_eq_right (ya.trans ab)]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ab) (K.pos _).le)

theorem lower (hx : 0 ≤ x) (hxy : x ≤ y) :
    K.area x + (y-x)*K.g y ≤ K.area y := by
  apply (le_sub_iff_add_le).mp
  apply K.above
  intro f h
  have v := K.below (hx.trans hxy) (K.extend h hx hxy)
  rw [min_eq_right hxy,max_eq_left hxy,min_self] at v
  exact (le_sub_iff_add_le).mpr v

theorem increasing (hx : 0 ≤ x) (hxy : x ≤ y) : K.area x ≤ K.area y :=
  le_trans (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hxy) (K.pos _).le))
    (K.lower hx hxy)

#print axioms lower
end Kernel
end
end DoubleSix.Bell
