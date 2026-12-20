import DoubleSix.StaticScalar

/-! The highest and lowest oriented solutions at one unordered pair of
sides. Here "highest" maximizes the first and minimizes the second. -/
namespace DoubleSix.PassBlock
noncomputable section

def ends (s t : Data) := response s t (max (base t s) 1)
def starts (s t : Data) := response s t (base t s)
def bias (s t : Data) := 2*s.m-4*s.p*t.m
def slope (s t : Data) := 4*(s.p*t.p)
def high (s t : Data) := peak (ends s t) (starts s t) (bias s t) (slope s t)
def low (s t : Data) := response t s (high s t)

structure Pair (s t : Data) (x y : ℝ) : Prop where
  first : x=price s t x y
  second : y=price t s y x

variable {s t : Data} (h : Transient s t)
include h

theorem ordered : ends s t ≤ starts s t :=
  antitone _ _ h.left (le_max_left (base t s) 1)

theorem composite (x : ℝ) :
    response s t (response t s x) = clip (ends s t) (starts s t) (bias s t+slope s t*x) :=
  compose _ _ _ _ h.left _

theorem combined {x y : ℝ} :
    Pair s t x y ↔
      x=clip (ends s t) (starts s t) (bias s t+slope s t*x) ∧ y=response t s x := by
  rw [← composite h]
  constructor
  · intro r
    have e := (simplify h.turn y x).mp r.second
    exact ⟨by rw [← e];exact (simplify h x y).mp r.first,e⟩
  rintro ⟨a,b⟩
  exact ⟨(simplify h x y).mpr (by rwa [b]),(simplify h.turn y x).mpr b⟩

theorem solution : Pair s t (high s t) (low s t) :=
  (combined h).mpr ⟨peak_fix (ordered h)
    (mul_nonneg (by norm_num) (mul_nonneg h.left h.right)) _,rfl⟩

theorem bounds {x y : ℝ} (w : Pair s t x y) : x ≤ high s t ∧ low s t ≤ y := by
  obtain ⟨e,g⟩ := (combined h).mp w
  have a : x ≤ high s t := peak_top (ordered h) e
  exact ⟨a,(antitone _ _ h.right a).trans_eq g.symm⟩

theorem unique {x y : ℝ} (r : slope s t < 1) (w : Pair s t x y) :
    x=high s t ∧ y=low s t := by
  obtain ⟨e,g⟩ := (combined h).mp w
  have a : x=high s t := by rw [high,peak,if_pos r];exact (subcritical r).mp e
  exact ⟨a,by rw [g,a];rfl⟩

#print axioms solution
#print axioms bounds
#print axioms unique
end
end DoubleSix.PassBlock
