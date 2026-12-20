import DoubleSix.Segment

/-! A computable certificate for a whole line segment in a finite
rational piecewise-affine circuit. Compare branches at the endpoints. -/
namespace DoubleSix.Piecewise
open DoubleSix.Segment Filter Topology

inductive Expr (S : Type) where
  | number (q : ℚ)
  | state (i : S)
  | add (a b : Expr S)
  | scale (q : ℚ) (a : Expr S)
  | pick (low : Bool) (a b : Expr S)

variable {S : Type}

def read (x : S → ℚ) : Expr S → ℚ
  | .number q => q
  | .state i => x i
  | .add a b => read x a + read x b
  | .scale q a => q * read x a
  | .pick low a b => if low then min (read x a) (read x b) else max (read x a) (read x b)

noncomputable def value (x : S → ℝ) : Expr S → ℝ
  | .number q => q
  | .state i => x i
  | .add a b => value x a + value x b
  | .scale q a => q * value x a
  | .pick low a b => if low then min (value x a) (value x b) else max (value x a) (value x b)

noncomputable def cast (x : S → ℚ) (s : S) : ℝ := x s

theorem agree (x : S → ℚ) (a : Expr S) : (read x a : ℝ) = value (cast x) a := by
  induction a with
  | number => rfl
  | state => rfl
  | add _ _ l r => simp [read,value,l,r]
  | scale _ _ l => simp [read,value,l]
  | pick k _ _ l r => cases k <;> simp [read,value,l,r]

theorem cont (a : Expr S) : Continuous (fun x => value x a) := by
  induction a with
  | number => exact continuous_const
  | state i => exact continuous_apply i
  | add _ _ l r => exact l.add r
  | scale _ _ h => exact continuous_const.mul h
  | pick k _ _ l r =>
    cases k
    · exact l.max r
    · exact l.min r

def Safe (x y : S → ℝ) : Expr S → Prop
  | .number _ | .state _ => True
  | .scale _ a => Safe x y a
  | .add a b => Safe x y a ∧ Safe x y b
  | .pick _ a b => Safe x y a ∧ Safe x y b ∧
      Align (value x a) (value x b) (value y a) (value y b) ∧
      (value x a < value x b → value x a ≤ value y b) ∧
      (value x b < value x a → value x b ≤ value y a)

def test (x y : S → ℚ) : Expr S → Bool
  | .number _ | .state _ => true
  | .scale _ a => test x y a
  | .add a b => test x y a && test x y b
  | .pick _ a b => test x y a && test x y b &&
    decide ((read x a ≤ read x b ∧ read y a ≤ read y b) ∨
            (read x b ≤ read x a ∧ read y b ≤ read y a)) &&
    decide (read x a < read x b → read x a ≤ read y b) &&
    decide (read x b < read x a → read x b ≤ read y a)

theorem test_iff (x y : S → ℚ) (a : Expr S) :
    test x y a = true ↔ Safe (cast x) (cast y) a := by
  induction a with
  | number | state => simp [test,Safe]
  | scale _ _ h => exact h
  | add _ _ l r => simp [test,Safe,l,r]
  | pick k _ _ l r =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,l,r,Safe,Align,← agree,Rat.cast_le,Rat.cast_lt,and_assoc]

theorem separate (x : S → ℝ) (a b : Expr S) :
    ∀ᶠ y in 𝓝 x, value x a < value x b → value x a ≤ value y b := by
  by_cases h : value x a < value x b
  · exact (tendsto_const_nhds.eventually_lt ((cont b).tendsto x) h).mono
      fun _ hx _ => hx.le
  · exact Eventually.of_forall fun _ lt => (h lt).elim

theorem near (x : S → ℝ) (a : Expr S) : ∀ᶠ y in 𝓝 x, Safe x y a := by
  induction a with
  | number | state => exact Eventually.of_forall fun _ => trivial
  | scale _ _ h => exact h
  | add _ _ l r => exact l.and r
  | pick _ a b l r => exact l.and (r.and ((align_near (cont a) (cont b) x).and
      ((separate x a b).and (separate x b a))))

theorem affine (x y : S → ℝ) (a : Expr S) (h : Safe x y a)
    (t : ℝ) (ht : 0 ≤ t) (lt : t ≤ 1) :
    value (line t x y) a = mix t (value x a) (value y a) := by
  induction a with
  | number => simp only [value,mix]; ring
  | state => rfl
  | add _ _ l r => simp only [value,l h.1,r h.2,mix]; ring
  | scale _ _ ih => simp only [value,ih h,mix]; ring
  | pick k _ _ l r =>
    simp only [value,l h.1,r h.2.1]
    cases k
    · exact mix_max ht lt h.2.2.1
    · exact mix_min ht lt h.2.2.1

/-- Dualize by swapping the players and negating terminal rewards.
This representation preserves nonnegative transition coefficients. -/
def dual : Expr S → Expr S
  | .number q => .number (-q)
  | .state i => .state i
  | .scale q a => .scale q (dual a)
  | .add a b => .add (dual a) (dual b)
  | .pick k a b => .pick (!k) (dual a) (dual b)

theorem dual_eq (x : S → ℝ) (a : Expr S) : value x (dual a) = -value (-x) a := by
  induction a with
  | number => simp [dual,value]
  | state => simp [dual,value]
  | scale _ _ h => simp [dual,value,h]
  | add _ _ l r => simp [dual,value,l,r,neg_add,add_comm]
  | pick k _ _ l r =>
    cases k <;> simp [dual,value,l,r,max_def,min_def] <;> split_ifs <;> linarith

def Positive : Expr S → Prop
  | .number _ | .state _ => True
  | .scale q a => 0 ≤ q ∧ Positive a
  | .add a b | .pick _ a b => Positive a ∧ Positive b

theorem positive_dual (a : Expr S) (h : Positive a) : Positive (dual a) := by
  induction a with
  | number | state => trivial
  | scale _ _ ih => exact ⟨h.1,ih h.2⟩
  | add _ _ l r | pick _ _ _ l r => exact ⟨l h.1,r h.2⟩

theorem monotone (a : Expr S) (h : Positive a) {x y : S → ℝ} (le : x ≤ y) :
    value x a ≤ value y a := by
  induction a with
  | number => exact le_rfl
  | state i => exact le i
  | scale q _ ih =>
    exact mul_le_mul_of_nonneg_left (ih h.2) (Rat.cast_nonneg.mpr h.1)
  | add _ _ l r => exact add_le_add (l h.1) (r h.2)
  | pick k _ _ l r =>
    cases k
    · exact max_le_max (l h.1) (r h.2)
    · exact min_le_min (l h.1) (r h.2)

#print axioms affine
#print axioms test_iff
end DoubleSix.Piecewise
