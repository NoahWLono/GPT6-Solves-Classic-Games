import DoubleSix.DancePhysical

/-! Outward propagation of enclosures. The same formula computes exact
extremal values and outer boxes. -/
namespace DoubleSix.Dance.Bounds
open Unlimited Full
noncomputable section

@[ext] structure Pair where
  lo : ℝ
  hi : ℝ

@[ext] structure Three where
  m : Pair
  n : Pair
  c : Pair

def Pair.inside (x y : Pair) := y.lo ≤ x.lo ∧ x.hi ≤ y.hi
def Three.inside (x y : Three) := x.m.inside y.m ∧ x.n.inside y.n ∧ x.c.inside y.c

def exercise (a : ℝ) := min 1 (2*a)
def owner (e : Three) : Pair :=
  ⟨rest e.n.lo e.m.hi,max (rest e.n.hi e.m.lo) (exercise (rest e.m.hi e.n.lo))⟩
def other (e : Three) : Pair :=
  ⟨after e.m.lo (owner e).hi,rest e.m.hi e.n.lo⟩
def centerBox (e : Three) : Pair :=
  let u := exercise (other e).lo
  let w := exercise (other e).hi
  ⟨middle e.c.lo e.c.hi u w,middle e.c.hi e.c.lo w u⟩
def output (e : Three) : Three := ⟨other e,owner e,centerBox e⟩

theorem r {a b x y : ℝ} (h : a ≤ b) (g : y ≤ x) : rest a x ≤ rest b y := by
  unfold rest
  linarith
theorem t {a b x y : ℝ} (h : a ≤ b) (g : y ≤ x) : after a x ≤ after b y := by
  unfold after
  linarith
theorem o {x y : ℝ} (h : x ≤ y) : exercise x ≤ exercise y := min_le_min le_rfl (by linarith)
theorem mid {a b c d x y u v : ℝ} (h : a ≤ b) (g : d ≤ c) (p : x ≤ y) (q : v ≤ u) :
    middle a c x u ≤ middle b d y v :=
  max_le_max (min_le_min (r h g) (t h q)) p

theorem monotone {x y : Three} (h : x.inside y) : (output x).inside (output y) := by
  obtain ⟨⟨m,M⟩,⟨n,N⟩,c,C⟩ := h
  have X : (owner x).inside (owner y) :=
    ⟨r n M,max_le_max (r N m) (o (r M n))⟩
  have Y : (other x).inside (other y) := ⟨t m X.2,r M n⟩
  exact ⟨Y,X,mid c C (o Y.1) (o Y.2),mid C c (o Y.2) (o Y.1)⟩

variable {j : Bool} (v : Cash.Board.Solution j) {b : Position} (f : Five b)

def inputs (b : Position) : Three :=
  ⟨⟨mMinus v b,mPlus v b⟩,⟨nMinus v b,nPlus v b⟩,
    ⟨exit j v.low (centered b),exit j v.high (centered b)⟩⟩

def actual (b : Position) : Three :=
  ⟨⟨v.low (theirs b false),v.high (theirs b false)⟩,⟨v.low (ours b false),v.high (ours b false)⟩,
    ⟨v.low (centered b),v.high (centered b)⟩⟩

include f

theorem evaluated : actual v b = output (inputs v b) := by
  have q := upper_other v f
  have h : v.high (ours b false) = (owner (inputs v b)).hi := by
    rw [upper_eq v f,upperB,choose,offer,← lower_roll v f]
    have a := opponent f v.greatest.1
    rw [names] at a
    have z : after (mPlus v b) (v.low (ours b false)) = rest (mPlus v b) (nMinus v b) :=
      a.symm.trans q
    rw [z]
    rfl
  have l : v.low (theirs b false) = (other (inputs v b)).lo := by
    rw [opponent f v.least.1,opposite,h];rfl
  have x := center_price f v.least.1
  have y := center_price f v.greatest.1
  rw [opposite,cashOut,cashOut,l,q] at x
  rw [names,cashOut,cashOut,l,q] at y
  exact Three.ext (Pair.ext l q) (Pair.ext (lower_roll v f) h) (Pair.ext x y)

theorem certified {box : Three} (h : (inputs v b).inside box) :
    (actual v b).inside (output box) := by
  rw [evaluated v f]
  exact monotone h

#print axioms evaluated
#print axioms certified
end
end DoubleSix.Dance.Bounds
