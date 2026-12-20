import DoubleSix.CashDice

/-! Rational instructions for the public turn trees. A toss with index
n visits its left branch with probability 1/(n+1). -/
namespace DoubleSix.Cash.Code
open Function
variable {S X : Type}

inductive Raw (S : Type) where
| pay (a : ℚ)
| next (s : S)
| fork (p : Bool) (l r : Raw S)
| toss (n : ℕ) (l r : Raw S)
| raise (t : Raw S)

noncomputable def real : Raw S → Tree S
| .pay a => .pay a
| .next s => .next s
| .fork p l r => .fork p (real l) (real r)
| .toss n l r => .toss (draw n) (real l) (real r)
| .raise t => .raise (real t)

noncomputable def liftQ (x : S → ℚ) (s : S) : ℝ := x s

def evalQ (i : Bool) (x : S → ℚ) : Raw S → ℚ
| .pay a => if i then -a else a
| .next s => x s
| .fork p l r =>
  if p=i then max (evalQ i x l) (evalQ i x r) else min (evalQ i x l) (evalQ i x r)
| .toss n l r =>
  let w := 1 / ((n:ℚ)+1)
  w * evalQ i x l + (1-w) * evalQ i x r
| .raise t => 2 * evalQ i x t

theorem eval_cast (i : Bool) (x : S → ℚ) (t : Raw S) :
    (evalQ i x t : ℝ) = bell i (liftQ x) (real t) := by
  induction t with
  | pay a => cases i <;> simp [evalQ,real,bell,signed]
  | next _ => rfl
  | fork p l r a b => by_cases h : p = i <;> simp [real,evalQ,bell,h,a,b]
  | toss n l r a b => simp [real,evalQ,bell,draw,Prob.mix,a,b]
  | raise t a => simp [real,evalQ,bell,a]

def tests (i : Bool) (x y : S → ℚ) : Raw S → Bool
| .pay _ | .next _ => true
| .fork _ l r =>
  decide (evalQ i x l < evalQ i x r → evalQ i x l < evalQ i y r) &&
  decide (evalQ i x r < evalQ i x l → evalQ i x r < evalQ i y l) &&
  tests i x y l && tests i x y r
| .toss _ l r => tests i x y l && tests i x y r
| .raise t => tests i x y t

theorem tests_iff (i : Bool) (x y : S → ℚ) (t : Raw S) :
    tests i x y t = true ↔ preserves i (liftQ x) (liftQ y) (real t) := by
  induction t with
  | pay _ | next _ => simp [tests,real,preserves]
  | fork p l r a b =>
    simp only [tests,real,preserves,Bool.and_eq_true,decide_eq_true_eq,a,b,← eval_cast,
      Rat.cast_lt,and_assoc]
  | toss n l r a b => simp [tests,real,preserves,a,b]
  | raise t a => exact a

def dice (f : X → Raw S) : List X → Raw S
| [] => .pay 1
| [r] => f r
| r::s::rs => .toss (rs.length+1) (f r) (dice f (s::rs))

theorem dice_eq (f : X → Raw S) (g : X → Tree S) (eq : ∀ r, real (f r) = g r)
    (rs : List X) : real (dice f rs) = lottery g rs := by
  induction rs with
  | nil => simp [dice,real,lottery]
  | cons r rs ih =>
    cases rs with
    | nil => exact eq r
    | cons s rs => rw [dice,real,eq,ih,lottery]

def stepQ (G : S → Raw S) (i : Bool) (x : S → ℚ) (s : S) := evalQ i x (G s)
def feeQ (G : S → Raw S) (i : Bool) (d : ℚ) (x : S → ℚ) (s : S) :=
  max (-4) (stepQ G i x s - d)
def chargedQ (G : S → Raw S) (i : Bool) (d : ℚ) (n : ℕ) :=
  (feeQ G i d)^[n] (fun _ => -4)
def ordinaryQ (G : S → Raw S) (i : Bool) (n : ℕ) :=
  (stepQ G i)^[n] (fun _ => -4)

variable (G : S → Raw S) (H : Game S) (ok : ∀ s, real (G s) = H s) (i : Bool)
include ok
theorem step_cast (x : S → ℚ) : liftQ (stepQ G i x) = step H i (liftQ x) := by
  funext s
  rw [liftQ,stepQ,eval_cast,ok,step]

theorem fee_cast (d : ℚ) (x : S → ℚ) :
    liftQ (feeQ G i d x) = fee H i d (liftQ x) := by
  funext s
  simp only [liftQ,feeQ,Rat.cast_max,Rat.cast_neg,Rat.cast_ofNat,
    Rat.cast_sub,stepQ,eval_cast,ok,fee,step]

theorem charged_cast (d : ℚ) (n : ℕ) :
    liftQ (chargedQ G i d n) = charged H i d n := by
  induction n with
  | zero => funext s; simp [chargedQ,liftQ,charged,initial]
  | succ n ih =>
    unfold chargedQ charged at *
    rw [iterate_succ_apply',iterate_succ_apply',fee_cast G H ok,ih]

theorem ordinary_cast (n : ℕ) : liftQ (ordinaryQ G i n) = ordinary H i n := by
  induction n with
  | zero => funext s; simp [ordinaryQ,liftQ,ordinary,initial]
  | succ n ih =>
    unfold ordinaryQ ordinary at *
    rw [iterate_succ_apply',iterate_succ_apply',step_cast G H ok,ih]

#print axioms tests_iff
#print axioms charged_cast
end DoubleSix.Cash.Code
