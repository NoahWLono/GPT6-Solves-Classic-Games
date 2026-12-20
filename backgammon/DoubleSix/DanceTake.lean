import DoubleSix.DanceSingle

/-! Security after an offer. The same reply applies to a first double
and to a redouble. -/
namespace DoubleSix.Dance
open Full Unlimited Cash Cash.Board
noncomputable section
variable {j : Bool} (v : Solution j) {b : Position}

theorem take_bound (f : Five b) (off : 0 ∈ b.val.2) :
    v.high (theirs b false) ≤ 11/61 := by
  have o := cross_rights v b
  rw [upper_other v f,lower_roll v f,rest,rest] at o
  rw [upper_other v f,rest]
  linarith [singles_exit v f off]

theorem take_physical (h : Matched b) (off : 0 ∈ b.val.2) :
    v.high (theirs b false) ≤ 11/61 := by
  obtain ⟨z,g,f⟩ := displayed h
  exact ((no_labels v).2 b z g false (some true)).le.trans
    (take_bound v f (g.2.mem_iff.mp off))

def accept (j : Bool) (s : Node) := Tree.raise (roll j (afterTake s))
def refuse (s : Node) : Cash.Tree Node := Tree.pay (signed s.2.1 1)

variable (p : Bool) (c : Rights) (ok : mayOffer (b,p,c))
include ok

theorem prices_reply :
    let s : Node := (b,p,c)
    let a := -2*v.high (theirs b false)
    IsGreatest (Entry.guarantees (table j) (!p) (accept j s)) a ∧
    IsGreatest (Entry.guarantees (table j) (!p) (refuse s)) (-1) ∧
    IsGreatest (Entry.guarantees (table j) (!p) (response j s)) (max (-1) a) := by
  let s : Node := (b,p,c)
  have h := phases v _ (.post s ok)
  have r := phases v _ (.offered s ok)
  have d := phases v _ (.terminal (signed p 1))
  cases p
  · have a := h.2.2.2.1
    have u := d.2.2.2.1
    have w := r.2.2.2.1
    rw [bell,roll_price,PriceBook.fixed_after_take _ v.greatest.1] at a
    rw [response,bell,bell,bell,roll_price,PriceBook.fixed_after_take _ v.greatest.1] at w
    simp only [s,afterTake,Bool.not_false,Bool.true_eq_false,Bool.false_eq_true,signed,if_false,if_true,
      neg_mul,← Exchange.negative_max] at a w ⊢
    exact ⟨a,u,w⟩
  · have a := h.2.2.1
    have u := d.2.2.1
    have w := r.2.2.1
    rw [bell,roll_price,PriceBook.fixed_after_take _ v.least.1,← names v] at a
    rw [response,bell,bell,bell,roll_price,PriceBook.fixed_after_take _ v.least.1,← names v] at w
    simp only [s,afterTake,Bool.not_true,Bool.false_eq_true,signed,if_false,if_true,
      Mirror.reverse,Exchange.reflect,Mirror.flip,Bool.not_false,neg_mul,mul_neg] at a w ⊢
    exact ⟨a,u,w⟩

include v in
theorem take (h : Matched b) (off : 0 ∈ b.val.2) :
    let s : Node := (b,p,c)
    ∃ a, IsGreatest (Entry.guarantees (table j) (!p) (accept j s)) a ∧
      IsGreatest (Entry.guarantees (table j) (!p) (refuse s)) (-1) ∧
      IsGreatest (Entry.guarantees (table j) (!p) (response j s)) a ∧
      39/61 ≤ a-(-1) := by
  obtain ⟨r,d,w⟩ := prices_reply v p c ok
  have m := take_physical v h off
  rw [max_eq_right (by linarith)] at w
  exact ⟨_,r,d,w,by linarith⟩

#print axioms prices_reply
#print axioms take
end
end DoubleSix.Dance
