import DoubleSix.Surface

/-! Penalize both coordinates of every supporting price. The midpoint
estimate controls the local error even when the original envelope has
a corner. Only approximate maximizers are needed. -/
namespace DoubleSix.Surface
noncomputable section

def bid (T a b x y : ℝ) := line a b x y - T*(a^2+b^2)
def bids (f : Family) (T x y : ℝ) :=
  {z : ℝ | ∃ a b, Face f a b ∧ z = bid T a b x y}
def smooth (f : Family) (T x y : ℝ) := sSup (bids f T x y)

variable {f : Family} {T x y z a b c d ε j : ℝ}

theorem flatBid (f : Family) (T x y : ℝ) : 0 ∈ bids f T x y :=
  ⟨0,0,face f.flat,by simp [bid,line]⟩

theorem ceiling (f : Family) (t : 0 ≤ T) (px : 0 ≤ x) (py : 0 ≤ y) :
    support f x y ∈ upperBounds (bids f T x y) := by
  rintro _ ⟨a,b,p,rfl⟩
  exact (sub_le_self _ (mul_nonneg t (add_nonneg (sq_nonneg a) (sq_nonneg b)))).trans
    (p.price x y px py)

theorem Face.worth (p : Face f a b) (t : 0 ≤ T) (px : 0 ≤ x) (py : 0 ≤ y) :
    bid T a b x y ≤ smooth f T x y :=
  le_csSup ⟨_,ceiling f t px py⟩ ⟨a,b,p,rfl⟩

theorem nonneg (f : Family) (t : 0 ≤ T) (px : 0 ≤ x) (py : 0 ≤ y) :
    0 ≤ smooth f T x y :=
  le_csSup ⟨_,ceiling f t px py⟩ (flatBid f T x y)

theorem under (f : Family) (t : 0 ≤ T) (px : 0 ≤ x) (py : 0 ≤ y) :
    smooth f T x y ≤ support f x y :=
  csSup_le ⟨0,flatBid f T x y⟩ (ceiling f t px py)

structure Near (f : Family) (T ε x y a b : ℝ) : Prop where
  valid : Face f a b
  good : 0 ≤ bid T a b x y
  gap : smooth f T x y - ε/2 ≤ bid T a b x y

theorem choose (f : Family) (T x y : ℝ) (ep : 0 < ε) :
    ∃ a b, Near f T ε x y a b := by
  by_cases p : smooth f T x y - ε/2 ≤ 0
  · obtain ⟨a,b,ok,h⟩ := flatBid f T x y
    exact ⟨a,b,ok,h.le,p.trans h.le⟩
  have lt : smooth f T x y - ε/2 < smooth f T x y := by linarith only [ep]
  obtain ⟨v,⟨a,b,ok,rfl⟩,lt'⟩ := exists_lt_of_lt_csSup ⟨0,flatBid f T x y⟩ lt
  exact ⟨a,b,ok,(lt_of_not_ge p).le.trans lt'.le,lt'.le⟩

theorem Near.quadratic (p : Near f T ε x y a b) (q : Face f c d)
    (t : 0 ≤ T) (px : 0 ≤ x) (py : 0 ≤ y) :
    bid T c d x y ≤ smooth f T x y + ε/2 - T/2 * ((c-a)^2+(d-b)^2) := by
  have upper := (p.valid.mid q).worth t px py
  have lower := p.gap
  unfold bid line at *
  linarith only [lower,upper]

theorem young (v : ℝ) (t : 0 < T) (jp : 0 ≤ j) (size : j ≤ T*ε) :
    v*j ≤ T/2 * v^2 + ε*j/2 := by
  apply le_of_mul_le_mul_left _ t
  linarith only [sq_nonneg (T*v-j),mul_nonneg jp (sub_nonneg.mpr size)]

theorem Near.win (p : Near f T ε x y a b) (t : 0 < T) (px : 0 ≤ x) (py : 0 ≤ y)
    (ep : 0 ≤ ε) (jp : 1 ≤ j) (size : j ≤ T*ε) :
    smooth f T (x-j) y ≤ smooth f T x y - a*j + ε*j := by
  apply csSup_le ⟨0,flatBid f T (x-j) y⟩
  rintro _ ⟨c,d,q,rfl⟩
  have g := p.quadratic q t.le px py
  have v := young (a-c) t (zero_le_one.trans jp) size
  have z := mul_nonneg t.le (sq_nonneg (d-b))
  unfold bid line at *
  linarith only [g,v,z,mul_le_mul_of_nonneg_left jp ep]

theorem Near.loss (p : Near f T ε x y a b) (t : 0 < T) (px : 0 ≤ x) (py : 0 ≤ y)
    (ep : 0 ≤ ε) (jp : 1 ≤ j) (size : j ≤ T*ε) :
    smooth f T x (y-j) ≤ smooth f T x y + b*j + ε*j := by
  apply csSup_le ⟨0,flatBid f T x (y-j)⟩
  rintro _ ⟨c,d,q,rfl⟩
  have g := p.quadratic q t.le px py
  have v := young (d-b) t (zero_le_one.trans jp) size
  have z := mul_nonneg t.le (sq_nonneg (c-a))
  unfold bid line at *
  linarith only [g,v,z,mul_le_mul_of_nonneg_left jp ep]

#print axioms Near.quadratic
#print axioms Near.win
#print axioms Near.loss
end
end DoubleSix.Surface
