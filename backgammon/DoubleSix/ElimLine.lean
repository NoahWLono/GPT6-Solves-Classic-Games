import DoubleSix.Piecewise

/-! A one-coordinate section of a rational piecewise-affine expression.
Every possible value at t lies on at least one of a finite list of
lines. We keep the intercepts symbolic in the other coordinates. -/
namespace DoubleSix.Eliminate
open DoubleSix.Piecewise
open Function

variable {S : Type} [DecidableEq S]

def replace (k : S) (r : Expr S) : Expr S → Expr S
  | .number u => .number u
  | .state i => if i=k then r else .state i
  | .add a b => .add (replace k r a) (replace k r b)
  | .scale q a => .scale q (replace k r a)
  | .pick p a b => .pick p (replace k r a) (replace k r b)

theorem replacement (k : S) (r : Expr S) (x : S → ℝ) (a : Expr S) :
    value x (replace k r a) = value (update x k (value x r)) a := by
  induction a with
  | number => rfl
  | state i => by_cases h : i=k <;> simp [replace,value,h,update]
  | add _ _ l r => simp only [replace,value,l,r]
  | scale _ _ h => simp only [replace,value,h]
  | pick _ _ _ l r => simp only [replace,value,l,r]

abbrev Line (S : Type) := ℚ × Expr S

def lines (k : S) : Expr S → List (Line S)
  | .number u => [(0,.number u)]
  | .state i => if i=k then [(1,.number 0)] else [(0,.state i)]
  | .add a b => (lines k a).flatMap (fun c => (lines k b).map
      (fun d => (c.1+d.1,.add c.2 d.2)))
  | .scale q a => (lines k a).map (fun c => (q*c.1,.scale q c.2))
  | .pick _ a b => lines k a ++ lines k b

noncomputable def atPoint (x : S → ℝ) (t : ℝ) (l : Line S) := l.1*t + value x l.2

def root (l : Line S) := Expr.scale (-1/l.1) l.2
def choices (k : S) (a : Expr S) :=
  ((lines k a).filter (fun l => decide (l.1 ≠ 0))).map root

theorem covers (k : S) (a : Expr S) (x : S → ℝ) (t : ℝ) :
    ∃ l ∈ lines k a, value (update x k t) a = atPoint x t l := by
  induction a with
  | number q =>
    exact ⟨(0,.number q),List.mem_cons_self,by simp [atPoint,value]⟩
  | state i =>
    by_cases h : i=k
    · exact ⟨(1,.number 0),by simp [lines,h],by simp [atPoint,value,h,update]⟩
    exact ⟨(0,.state i),by simp [lines,h],by simp [atPoint,value,update,h]⟩
  | add a b left right =>
    obtain ⟨c,hc,ec⟩ := left
    obtain ⟨d,hd,ed⟩ := right
    refine ⟨(c.1+d.1,.add c.2 d.2),List.mem_flatMap.mpr ⟨c,hc,
      List.mem_map.mpr ⟨d,hd,rfl⟩⟩,?_⟩
    rw [value,ec,ed]
    simp only [atPoint,value,Rat.cast_add]
    ring
  | scale q a left =>
    obtain ⟨c,hc,ec⟩ := left
    refine ⟨(q*c.1,.scale q c.2),List.mem_map.mpr ⟨c,hc,rfl⟩,?_⟩
    rw [value,ec]
    simp only [atPoint,value,Rat.cast_mul]
    ring
  | pick low a b left right =>
    obtain ⟨c,hc,ec⟩ := left
    obtain ⟨d,hd,ed⟩ := right
    rw [value,ec,ed,lines]
    have l := List.mem_append_left (lines k b) hc
    have r := List.mem_append_right (lines k a) hd
    rcases le_total (atPoint x t c) (atPoint x t d) with h|h
    · cases low
      · exact ⟨d,r,max_eq_right h⟩
      exact ⟨c,l,min_eq_left h⟩
    cases low
    · exact ⟨c,l,max_eq_left h⟩
    exact ⟨d,r,min_eq_right h⟩

omit [DecidableEq S] in
theorem root_at (x : S → ℝ) {l : Line S} {t : ℝ}
    (nz : l.1 ≠ 0) (eq : atPoint x t l = 0) : value x (root l) = t := by
  have ne : (l.1:ℝ) ≠ 0 := by exact_mod_cast nz
  unfold atPoint at eq
  rw [root,value,Rat.cast_div,Rat.cast_neg,Rat.cast_one,div_mul_eq_mul_div,div_eq_iff ne]
  linarith only [eq]

#print axioms covers
end DoubleSix.Eliminate
