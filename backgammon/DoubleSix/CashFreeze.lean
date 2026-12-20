import DoubleSix.CashSamples

/-! Freeze *both* sides' decisions at one rational continuation.
A sufficiently advanced charged sweep gives choices valid at the
least fixed point, including where the fixed point has ties. -/
namespace DoubleSix.Cash.Pivot
open Code Function
variable {S : Type} (i : Bool) (v : S → ℚ)

def freeze : Raw S → Raw S
| .pay a => .pay a
| .next s => .next s
| .raise t => .raise (freeze t)
| .toss n l r => .toss n (freeze l) (freeze r)
| .fork p l r =>
  let useFirst := if p=i then decide (evalQ i v r ≤ evalQ i v l)
    else decide (evalQ i v l ≤ evalQ i v r)
  if useFirst then freeze l else freeze r

theorem choose_price {a : S → ℝ} (lo : liftQ v ≤ a) (t : Raw S)
    (h : preserves i a (liftQ v) (real t)) :
    bell i a (real (freeze i v t)) = bell i a (real t) := by
  induction t with
  | pay _ | next _ => rfl
  | raise _ ih => rw [freeze,real,real,bell,bell,ih h]
  | toss _ _ _ l r => rw [freeze,real,real,bell,bell,l h.1,r h.2]
  | fork p l r left right =>
    have one {a b : Raw S} (le : evalQ i v a ≤ evalQ i v b) :
        bell i (liftQ v) (real a) ≤ bell i (liftQ v) (real b) := by
      rw [← eval_cast,← eval_cast,Rat.cast_le]
      exact le
    have u := left h.2.2.1
    have w := right h.2.2.2
    by_cases e : p=i
    · simp only [freeze,if_pos e,decide_eq_true_eq,real,bell]
      split
      next q => exact u.trans (max_eq_left (same_choice lo h.1 (one q))).symm
      next q => exact w.trans (max_eq_right (same_choice lo h.2.1 (one (le_of_not_ge q)))).symm
    simp only [freeze,if_neg e,decide_eq_true_eq,real,bell]
    split
    next q => exact u.trans (min_eq_left (same_choice lo h.2.1 (one q))).symm
    next q => exact w.trans (min_eq_right (same_choice lo h.1 (one (le_of_not_ge q)))).symm

variable (R : S → Raw S)

def policy := stepQ (fun s => freeze i v (R s)) i

noncomputable section
def op := step (fun s => real (freeze i v (R s))) i

theorem matches_op (x : S → ℚ) : liftQ (policy i v R x) = op i v R (liftQ x) :=
  step_cast _ _ (fun _ => rfl) _ _

theorem free_at (H : Game S) (link : ∀ s, real (R s) = H s) :
    op i v R (liftQ v) = step H i (liftQ v) := by
  funext s
  rw [op,step,step,← link]
  exact choose_price i v le_rfl _ (own _ _ _)

variable [DecidableEq S]

theorem affine_tree (x : S → ℝ) (j : S) (z : ℝ) (t : Raw S) :
    let f := fun y => bell i y (real (freeze i v t))
    f (update x j z) = f x + (z-x j)*(f (unit j)-f 0) := by
  induction t with
  | pay a => simp [freeze,real,bell]
  | next s =>
    simp only [freeze,real,bell,unit,Pi.zero_apply]
    rw [update_point,update_point (0:S → ℝ)]
    simp
  | raise t h => simp only [freeze,real,bell,h];ring
  | toss n l r a b => simp only [freeze,real,bell,Prob.mix,a,b];ring
  | fork p l r a b =>
    simp only [freeze]
    split_ifs <;> first | exact a | exact b

theorem linear : LinearIn (op i v R) := fun x j s z => affine_tree i v x j z (R s)

theorem bracket {H : Game S} {a : S → ℝ} (link : ∀ s, real (R s) = H s)
    (w : Witness H i a) (hw : liftQ v = w.v) : Bracket (op i v R) (liftQ v) a := by
  have lo : liftQ v ≤ a := hw.le.trans w.lower
  refine ⟨increasing _ _,linear i v R,?_,lo,?_⟩
  · funext s
    have h : preserves i a (liftQ v) (real (R s)) := by rw [hw,link];exact w.apart s
    rw [op,step,choose_price _ _ lo _ h,link]
    exact congrFun w.fixed s
  · intro s
    rw [free_at _ _ _ H link,hw]
    exact (lt_add_of_pos_right _ w.pos).trans_le (w.slack s)

#print axioms bracket
end
end DoubleSix.Cash.Pivot
