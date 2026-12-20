import DoubleSix.DanceCriterion

/-! Choosing whether to roll. The comparison is between best attainable
guarantees after committing to the selected action. -/
namespace DoubleSix.Dance
open Unlimited Full Cash Cash.Board
noncomputable section

theorem loss {x y m M : ℝ} (cap : M ≤ 3) (mm : m ≤ M)
    (order : after M y ≤ y) (hi : offer M y ≤ x) :
    min (7*(x-y)/18) (53/549) ≤ y-2*after m x := by
  unfold after at order ⊢
  unfold offer after at hi
  rcases min_le_iff.mp hi with h|h
  · exact min_le_of_right_le (by linarith)
  exact min_le_of_left_le (by linarith)

def double (j : Bool) (b : Position) := response j (ours b false)

variable {j : Bool} (v : Solution j) {b : Position}

theorem after_offer : bell false v.low (double j b) = min 1 (2*v.low (theirs b false)) := by
  have e : R j v.low (theirs b false) = v.low (theirs b false) :=
    PriceBook.fixed_after_take j v.least.1 (ours b false)
  simp only [double,response,bell,roll_price]
  change min 1 (2*R j v.low (theirs b false)) = _
  rw [e]

variable (f : Five b)
include f

theorem amount :
    min (7*gap v (ours b false)/18) (53/549) ≤
      v.low (ours b false) - 2*v.low (theirs b false) := by
  have e : v.high (theirs b false) = after (mPlus v b) (v.low (ours b false)) := by
    rw [opponent f v.greatest.1,names];rfl
  have h : offer (mPlus v b) (v.low (ours b false)) ≤ v.high (ours b false) := by
    rw [offer,← e]
    exact (le_max_right _ _).trans_eq (compatible v.greatest.1 b).symm
  have o := cross_rights v b
  rw [e] at o
  rw [opponent f v.least.1,opposite]
  exact loss (m_bounds v f).2.1 (ordered v b).1 o h

theorem decision :
    IsGreatest (Entry.guarantees (table j) false (roll j (ours b false))) (v.low (ours b false)) ∧
    IsGreatest (Entry.guarantees (table j) false (double j b)) (min 1 (2*v.low (theirs b false))) ∧
    min (7*gap v (ours b false)/18) (53/549) ≤
      v.low (ours b false)-min 1 (2*v.low (theirs b false)) := by
  have r := (phases v _ (.rolling (ours b false))).2.2.1
  rw [roll_price,← waits_for_roll v f] at r
  have d := (phases v _ (.offered (ours b false) (.inr rfl))).2.2.1
  rw [← after_offer v]
  refine ⟨r,d,?_⟩
  rw [after_offer]
  exact (amount v f).trans (sub_le_sub_left (min_le_right _ _) _)

theorem tie :
    bell false v.low (double j b) = v.low (ours b false) ↔
      agree v b ∧ 97*mPlus v b = 86*nMinus v b := by
  rw [after_offer]
  have key (a : agree v b) : v.low (theirs b false) = rest (mPlus v b) (nMinus v b) :=
    ((v.saddle_iff _).mp ((criterion_other v f).mpr a)).trans (upper_other v f)
  constructor
  · intro e
    have h := (decision v f).2.2
    rw [e,sub_self] at h
    have sg : gap v (ours b false) ≤ 0 := by
      rcases min_le_iff.mp h with le|le <;> linarith
    have p : Cash.saddle (table j) (ours b false) :=
      (v.saddle_iff _).mpr (le_antisymm (v.order _) (sub_nonpos.mp sg))
    have a := (criterion v f).mp p
    rw [key a,lower_roll v f] at e
    refine ⟨a,?_⟩
    have c := (min_le_right _ _).trans' e.ge
    unfold rest at c
    linarith [a.2.2]
  rintro ⟨a,e⟩
  rw [key a,lower_roll v f]
  unfold rest
  rw [min_eq_right (by linarith [(m_bounds v f).2.1])]
  linarith

#print axioms decision
#print axioms tie
end
end DoubleSix.Dance
