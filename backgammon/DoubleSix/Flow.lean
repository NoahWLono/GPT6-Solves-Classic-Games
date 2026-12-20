import DoubleSix.Monitor

/-! Positive finite sums on states, evaluated as functionals. A unit of
mass is probability times current stake, in initial-stake units. -/
namespace DoubleSix.Flow
open DoubleSix.Plan
variable {S : Type}

abbrev Mass (S : Type) := (S → ℝ) → ℝ
def one (s : S) : Mass S := fun f => f s
noncomputable def mul (r : ℝ) (a : Mass S) : Mass S := fun f => r*a f

inductive Distribution : Mass S → Prop
  | zero : Distribution 0
  | point (s : S) : Distribution (one s)
  | plus {a b} (l : Distribution a) (r : Distribution b) : Distribution (a+b)
  | times {a} (q : ℝ) (hq : 0 ≤ q) (h : Distribution a) : Distribution (mul q a)

/-- Outcomes of any response to a selected tree. The two scalars are
positive and negative terminal rewards, tracked separately. An exit is
charged its entire eventual payoff, with the no-offer bound of three. -/
inductive Resolve : Plan.Tree S → ℝ → ℝ → Mass S → Prop
  | prize (q : ℚ) : Resolve (.prize q) (max (q:ℝ) 0) (max (-(q:ℝ)) 0) 0
  | exit {u v} (pos : 0 ≤ u) (neg : 0 ≤ v) (small : u+v ≤ 3) : Resolve .exit u v 0
  | later (s : S) : Resolve (.later s) 0 0 (one s)
  | add {a b u v f g A B} (l : Resolve a u v A) (r : Resolve b f g B) :
      Resolve (.add a b) (u+f) (v+g) (A+B)
  | weight (q : ℚ) {a u v A} (h : Resolve a u v A) :
      Resolve (.scale q a) (q*u) (q*v) (mul q A)
  | left {a b u v A} (h : Resolve a u v A) : Resolve (.fork a b) u v A
  | right {a b u v A} (h : Resolve b u v A) : Resolve (.fork a b) u v A
  | mix {t u v f g A B} (q : ℝ) (lo : 0 ≤ q) (hi : q ≤ 1)
      (l : Resolve t u v A) (r : Resolve t f g B) :
      Resolve t (q*u+(1-q)*f) (q*v+(1-q)*g) (mul q A + mul (1-q) B)

theorem possible (t : Plan.Tree S) : ∃ u v A, Resolve t u v A := by
  induction t with
  | prize q => exact ⟨_,_,_,.prize q⟩
  | exit => exact ⟨0,0,0,.exit le_rfl le_rfl (by norm_num)⟩
  | later s => exact ⟨_,_,_,.later s⟩
  | add a b l r =>
    obtain ⟨_,_,_,h⟩ := l
    obtain ⟨_,_,_,g⟩ := r
    exact ⟨_,_,_,.add h g⟩
  | scale q a ih =>
    obtain ⟨_,_,_,h⟩ := ih
    exact ⟨_,_,_,.weight q h⟩
  | fork a b l _ =>
    obtain ⟨_,_,_,h⟩ := l
    exact ⟨_,_,_,.left h⟩

theorem distribution {t : Plan.Tree S} {u v A} (r : Resolve t u v A) (l : Legal t) :
    Distribution A := by
  induction r with
  | prize | exit => exact .zero
  | later s => exact .point s
  | add _ _ a b => exact .plus (a l.1) (b l.2)
  | weight q _ h => exact .times _ (Rat.cast_nonneg.mpr l.1) (h l.2)
  | left _ h => exact h l.1
  | right _ h => exact h l.2
  | mix q lo hi _ _ a b => exact .plus (.times q lo (a l)) (.times _ (sub_nonneg.mpr hi) (b l))

private theorem balance {q u v a : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1) (l : a ≤ u) (r : a ≤ v) :
    a ≤ q*u+(1-q)*v := by
  linarith [mul_le_mul_of_nonneg_left l lo,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hi)]

private theorem both {q u v a : ℝ} (lo : 0 ≤ q) (hi : q ≤ 1) (l : u ≤ a) (r : v ≤ a) :
    q*u+(1-q)*v ≤ a := by
  linarith [mul_le_mul_of_nonneg_left l lo,mul_le_mul_of_nonneg_left r (sub_nonneg.mpr hi)]

theorem resolve (x h : S → ℝ) {t : Plan.Tree S} {u v A} (r : Resolve t u v A)
    (l : Legal t) : 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ cost t ∧
      guarantee x t ≤ u-v+A x ∧ A h ≤ risk h t := by
  induction r with
  | prize q =>
    simp only [cost,guarantee,risk,Pi.zero_apply]
    rcases le_total (q:ℝ) 0 with e|e
    · rw [max_eq_right e,max_eq_left (neg_nonneg.mpr e),abs_of_nonpos e]
      constructor
      · exact le_rfl
      exact ⟨neg_nonneg.mpr e,by linarith,by linarith,le_rfl⟩
    · rw [max_eq_left e,max_eq_right (neg_nonpos.mpr e),abs_of_nonneg e]
      exact ⟨e,le_rfl,by linarith,by linarith,le_rfl⟩
  | exit pu pv small =>
    simp only [guarantee,risk,cost,Pi.zero_apply]
    exact ⟨pu,pv,small,by linarith,le_rfl⟩
  | later s => simp [guarantee,risk,cost,one]
  | add _ _ a b =>
    obtain ⟨pu,pv,c,g,w⟩ := a l.1
    obtain ⟨pu',pv',c',g',w'⟩ := b l.2
    simp only [guarantee,risk,cost,Pi.add_apply]
    exact ⟨add_nonneg pu pu',add_nonneg pv pv',by linarith,by linarith,add_le_add w w'⟩
  | weight q _ ih =>
    obtain ⟨pu,pv,c,g,w⟩ := ih l.2
    have pos : (0:ℝ) ≤ q := Rat.cast_nonneg.mpr l.1
    simp only [guarantee,risk,cost,mul]
    refine ⟨mul_nonneg pos pu,mul_nonneg pos pv,?_,?_,mul_le_mul_of_nonneg_left w pos⟩
    · rw [← mul_add]; exact mul_le_mul_of_nonneg_left c pos
    · rw [← mul_sub,← mul_add]; exact mul_le_mul_of_nonneg_left g pos
  | left _ ih =>
    obtain ⟨pu,pv,c,g,w⟩ := ih l.1
    exact ⟨pu,pv,le_max_of_le_left c,min_le_of_left_le g,le_max_of_le_left w⟩
  | right _ ih =>
    obtain ⟨pu,pv,c,g,w⟩ := ih l.2
    exact ⟨pu,pv,le_max_of_le_right c,min_le_of_right_le g,le_max_of_le_right w⟩
  | mix q lo hi _ _ a b =>
    obtain ⟨pu,pv,c,g,w⟩ := a l
    obtain ⟨pu',pv',c',g',w'⟩ := b l
    simp only [mul,Pi.add_apply]
    exact ⟨balance lo hi pu pu',balance lo hi pv pv',by linarith [both lo hi c c'],
      by linarith [balance lo hi g g'],both lo hi w w'⟩

#print axioms resolve
end DoubleSix.Flow
