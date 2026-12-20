import DoubleSix.Extrema

/-! A turn is a finite public tree. The only stake transition is an
accepted offer. Its factor applies to all subsequent payments. The two
players are named by Booleans. False is player zero. -/
namespace DoubleSix.Cash
noncomputable section

structure Prob where
  w : ℝ
  lo : 0 ≤ w
  hi : w ≤ 1

namespace Prob
def mix (p : Prob) (x y : ℝ) := p.w*x+(1-p.w)*y
def left : Prob := ⟨1,zero_le_one,le_rfl⟩
def right : Prob := ⟨0,le_rfl,zero_le_one⟩
@[simp] theorem use_left (x y : ℝ) : left.mix x y = x := by simp [mix,left]
@[simp] theorem use_right (x y : ℝ) : right.mix x y = y := by simp [mix,right]

variable {x y a b z : ℝ}
theorem mono (p : Prob) (h : x ≤ a) (g : y ≤ b) : p.mix x y ≤ p.mix a b :=
  add_le_add (mul_le_mul_of_nonneg_left h p.lo)
    (mul_le_mul_of_nonneg_left g (sub_nonneg.mpr p.hi))

@[simp] theorem common (p : Prob) (x : ℝ) : p.mix x x = x := by unfold mix; ring

theorem lower (p : Prob) (l : z ≤ x) (r : z ≤ y) : z ≤ p.mix x y :=
  (p.common z).ge.trans (p.mono l r)
theorem upper (p : Prob) (l : x ≤ z) (r : y ≤ z) : p.mix x y ≤ z :=
  (p.mono l r).trans (p.common z).le

theorem add (p : Prob) (x y a b : ℝ) :
    p.mix (x+a) (y+b) = p.mix x y + p.mix a b := by unfold mix; ring

theorem sub (p : Prob) (x y a b : ℝ) :
    p.mix (x-a) (y-b) = p.mix x y - p.mix a b := by unfold mix; ring

theorem neg (p : Prob) (x y : ℝ) :
    p.mix (-x) (-y) = - p.mix x y := by unfold mix; ring

theorem mul (p : Prob) (z x y : ℝ) :
    p.mix (z*x) (z*y) = z * p.mix x y := by unfold mix; ring

end Prob

inductive Tree (S : Type) where
| pay (a : ℝ)
| next (s : S)
| fork (p : Bool) (l r : Tree S)
| toss (w : Prob) (l r : Tree S)
| raise (t : Tree S)

variable {S : Type}

def signed (i : Bool) (x : ℝ) := if i then -x else x
theorem flip (i : Bool) (x : ℝ) : signed (!i) x = -signed i x := by cases i <;> simp [signed]
theorem abs_signed (i : Bool) (x : ℝ) : |signed i x| = |x| := by cases i <;> simp [signed]

def bell (i : Bool) (x : S → ℝ) : Tree S → ℝ
| .pay a => signed i a
| .next s => x s
| .fork p l r => if p=i then max (bell i x l) (bell i x r) else min (bell i x l) (bell i x r)
| .toss w l r => w.mix (bell i x l) (bell i x r)
| .raise t => 2 * bell i x t

/-- Both players cooperate in maximizing an unsigned charge. -/
def worst (q : ℝ) (f : ℝ → ℝ) (x : S → ℝ) : Tree S → ℝ
| .pay a => f a
| .next s => x s
| .fork _ l r => max (worst q f x l) (worst q f x r)
| .toss w l r => w.mix (worst q f x l) (worst q f x r)
| .raise t => q * worst q f x t

def risk (x : S → ℝ) := worst 1 (fun _ => 0) x
def cash (x : S → ℝ) := worst 2 abs x

def quiet (i : Bool) : Tree S → Prop
| .pay _ | .next _ => True
| .fork p l r => quiet i l ∧ (p ≠ i → quiet i r)
| .toss _ l r => quiet i l ∧ quiet i r
| .raise _ => False

def valid : Tree S → Prop
| .pay a => 1 ≤ |a| ∧ |a| ≤ 3
| .next _ => True
| .fork _ l r | .toss _ l r => valid l ∧ valid r
| .raise t => valid t

variable {i : Bool} {x y : S → ℝ} {q : ℝ} {f : ℝ → ℝ}

theorem bell_mono (i : Bool) (h : x ≤ y) (t : Tree S) : bell i x t ≤ bell i y t := by
  induction t with
  | pay _ => exact le_rfl
  | next s => exact h s
  | fork p l r a b =>
    simp only [bell]
    split
    · exact max_le_max a b
    exact min_le_min a b
  | toss w l r a b => exact w.mono a b
  | raise t a => exact mul_le_mul_of_nonneg_left a (by norm_num : (0:ℝ) ≤ 2)

theorem worst_mono (pos : 0 ≤ q) (f : ℝ → ℝ) (h : x ≤ y) (t : Tree S) :
    worst q f x t ≤ worst q f y t := by
  induction t with
  | pay _ => exact le_rfl
  | next s => exact h s
  | fork p l r a b => exact max_le_max a b
  | toss w l r a b => exact w.mono a b
  | raise t a => exact mul_le_mul_of_nonneg_left a pos

theorem worst_pos (pos : 0 ≤ q) (fp : ∀ a, 0 ≤ f a) (hx : ∀ s, 0 ≤ x s) (t : Tree S) :
    0 ≤ worst q f x t := by
  induction t with
  | pay a => exact fp a
  | next s => exact hx s
  | fork p l r a _ => exact le_max_of_le_left a
  | toss w l r a b => exact w.lower a b
  | raise t a => exact mul_nonneg pos a

theorem exchange (i : Bool) (x : S → ℝ) (t : Tree S) :
    bell (!i) (-x) t = -bell i x t := by
  induction t with
  | pay a => exact flip i a
  | next _ => rfl
  | fork p l r a b =>
    simp only [bell,a,b]
    cases p <;> cases i <;> simp [min_def,max_def] <;> split_ifs <;> linarith
  | toss w l r a b => simp only [bell,a,b,Prob.neg]
  | raise t a => simp only [bell,a,mul_neg]

theorem continuous_bell (i : Bool) (t : Tree S) : Continuous (fun x => bell i x t) := by
  induction t with
  | pay a => exact continuous_const
  | next s => exact continuous_apply s
  | fork p l r a b =>
    simp only [bell]
    by_cases h : p=i
    · simp only [if_pos h]; exact a.max b
    simp only [if_neg h];exact a.min b
  | toss w l r a b => exact (continuous_const.mul a).add (continuous_const.mul b)
  | raise t a => exact continuous_const.mul a

abbrev Game (S : Type) := S → Tree S
def step (G : Game S) (i : Bool) (x : S → ℝ) (s : S) := bell i x (G s)
theorem increasing (G : Game S) (i : Bool) : Monotone (step G i) :=
  fun _ _ h s => bell_mono i h (G s)
theorem continuous_step (G : Game S) (i : Bool) : Continuous (step G i) :=
  continuous_pi fun s => continuous_bell i (G s)

/-- Conditions checked for the actual 15-checker turn tree. -/
structure Rules (G : Game S) : Prop where
  awards : ∀ s, valid (G s)
  closed : ∀ i s, quiet i (G s)
  budget : ∀ B : ℝ, 3 ≤ B → ∀ s, cash (fun _ => B) (G s) ≤ 2*B
  stops : ∃ n : ℕ, ∃ ρ : ℝ, ρ < 1 ∧ ∀ s,
    (fun x a => risk x (G a))^[n] (fun _ => 1) s ≤ ρ

end
end DoubleSix.Cash
