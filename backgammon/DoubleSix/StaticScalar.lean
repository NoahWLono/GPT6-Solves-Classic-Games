import DoubleSix.StaticRoot

namespace DoubleSix.PassBlock
noncomputable section

/-- Roller signs. Probability of an empty turn and the three
unconditional contributions from rolls with mandatory moves. -/
structure Data where
  p : ℝ
  m : ℝ
  n : ℝ
  c : ℝ

structure Transient (s t : Data) : Prop where
  left : 0 ≤ s.p
  right : 0 ≤ t.p
  small : s.p*t.p < 1

variable {s t : Data}
theorem Transient.turn (h : Transient s t) : Transient t s :=
  ⟨h.right,h.left,(mul_comm t.p s.p).trans_lt h.small⟩

def base (s t : Data) := (s.n-s.p*t.m)/(1-s.p*t.p)
def response (s t : Data) := row (base s t) s.m s.p
def other (s : Data) (y : ℝ) := s.m-s.p*y
def wait (s t : Data) (x : ℝ) := s.n-s.p*other t x
def quote (s : Data) (y : ℝ) := min 1 (2*other s y)
def price (s t : Data) (x y : ℝ) := max (wait s t x) (quote s y)

theorem comparisons {p q a b x : ℝ} (lt : p*q < 1) :
    (x ≤ a-p*(b-q*x) ↔ x ≤ (a-p*b)/(1-p*q)) ∧
    (a-p*(b-q*x) ≤ x ↔ (a-p*b)/(1-p*q) ≤ x) := by
  have pos : 0 < 1-p*q := by linarith
  rw [le_div_iff₀ pos,div_le_iff₀ pos]
  constructor <;> constructor <;> intro h <;> linarith

theorem simplify (h : Transient s t) (x y : ℝ) :
    x=price s t x y ↔ x=response s t y := by
  have c := comparisons (x:=x) (a:=s.n) (b:=t.m) h.small
  rw [price,response,row_eq,le_antisymm_iff,le_antisymm_iff (a:=x) (b:=max _ _)]
  simp only [wait,other,quote,base,le_max_iff,max_le_iff,c.1,c.2]

def center (s t : Data) (u w : ℝ) :=
  max (min ((s.c-s.p*t.c)/(1-s.p*t.p)) (s.c-s.p*w)) u

theorem middle (h : Transient s t) {x y u w : ℝ}
    (e : x=max (s.c-s.p*y) u) (g : y=max (t.c-t.p*x) w) :
    x=center s t u w := by
  have f : Antitone (fun z => s.c-s.p*z) :=
    fun _ _ k => sub_le_sub_left (mul_le_mul_of_nonneg_left k h.left) _
  have a : s.c-s.p*max (t.c-t.p*x) w = min (s.c-s.p*(t.c-t.p*x)) (s.c-s.p*w) := f.map_max
  rw [g,a] at e
  have c := comparisons (x:=x) (a:=s.c) (b:=t.c) h.small
  rw [le_antisymm_iff] at e ⊢
  simp only [center,max_le_iff,le_max_iff,min_le_iff,le_min_iff,c.1,c.2] at e ⊢
  exact e

#print axioms simplify
#print axioms middle
end
end DoubleSix.PassBlock
