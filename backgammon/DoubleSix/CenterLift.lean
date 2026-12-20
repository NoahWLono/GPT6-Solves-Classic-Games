import DoubleSix.CenterRecover

/-! Reconstructing all three rights gives a bijection on real fixed
points. The reduced operator requires only bounded stopping games. -/
namespace DoubleSix.Center
open Arena Full Unlimited
noncomputable section

theorem reassemble {j : Bool} {x : Node → ℝ}
    (c : sectionAt x none = price j (taker x))
    (u : ∀ i, sectionAt x (some i) = optionPrice i (offer x)) : F j x = x := by
  have a (s : State) :
      quote s.2.1 (wait j (sectionAt x none) s) (taker x s) = sectionAt x none s := by
    rw [c];exact fixes _ _ _
  have b (i : Bool) (s : State) :
      exercise i s.2.1 (wait false (sectionAt x (some i)) s) (offer x s) =
        sectionAt x (some i) s := by
    rw [u];exact option_eq _ _ _
  have post (s : Node) : R j x (afterTake s) = x (afterTake s) := by
    let t : State := (s.1,s.2.1,())
    change R j x (t.1,t.2.1,some (!t.2.1)) = sectionAt x (some (!t.2.1)) t
    rw [section_roll,show jac j (some (!t.2.1))=false by simp [jac]]
    have h := b (!t.2.1) t
    rw [exercise,if_neg (by cases t.2.1 <;> decide : ¬t.2.1=(!t.2.1))] at h
    exact h
  funext s
  rcases s with ⟨r,p,cube⟩
  let t : State := (r,p,())
  change F j x (t.1,t.2.1,cube) = x (t.1,t.2.1,cube)
  rw [F,post,section_roll]
  cases cube with
  | none =>
    have yes : mayOffer (t.1,t.2.1,none) := Or.inl rfl
    rw [if_pos yes,show jac j none=j by simp [jac]]
    exact a t
  | some i =>
    rw [show jac j (some i)=false by simp [jac]]
    have eq := b i t
    cases p <;> cases i <;>
      simpa [t,mayOffer,afterTake,sectionAt,exercise,offer,spot,taker,owned] using eq

def solveCenter (z : Table) := price false (taker (expand z))

theorem reduced {x : Node → ℝ} (h : F false x=x) :
    solveCenter (sectionAt x none) = sectionAt x none := by
  rw [solveCenter,recover h,← first_price h]

theorem lifted {z : Table} (h : solveCenter z=z) : F false (expand z)=expand z := by
  refine reassemble ((restrict_expand z).trans h.symm) ?_
  intro i
  have e : sectionAt (expand z) (some i) = optionPrice i z := by
    funext s
    rcases s with ⟨b,p,⟨⟩⟩
    rfl
  rw [e]
  exact (congrArg (optionPrice i) h.symm).trans (settle i (taker (expand z))).symm

def solutions : {z : Table // solveCenter z=z} ≃ {x : Node → ℝ // F false x=x} where
  toFun z := ⟨expand z.val,lifted z.property⟩
  invFun x := ⟨sectionAt x.val none,reduced x.property⟩
  left_inv z := Subtype.ext (restrict_expand z.val)
  right_inv x := Subtype.ext (recover x.property)

#print axioms reassemble
#print axioms solutions
end
end DoubleSix.Center
