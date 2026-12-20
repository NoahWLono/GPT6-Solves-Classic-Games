import DoubleSix.LoneOrder

/-! Every legal rival of the prescribed move either has the same
payoff, or compares one of two possible successors, determined just
by the distance after the roll and the opposing checker. -/
namespace DoubleSix.Lone
open DoubleSix.Rules
open DoubleSix.Last (board)

variable {x y d e n : Nat}

theorem optional (ok : live x y) (pd : Die d) (pe : Die e) (ne : d ≠ e)
    (one : d < x) (other : e < x) :
    Preferred (choice x y (d,e)) (route x y d e) ∧
    Preferred (choice x y (d,e)) (route x y e d) := by
  have dx : ¬x ≤ d := by omega
  have ex : ¬x ≤ e := by omega
  by_cases hd : x+y=25+d
  · have h := split_case ok pd pe ne one other hd
    by_cases w : 6 < x-(d+e)
    · simp [choice,lead,dx,ex,w,hd]
      exact ⟨self _,by simpa only [w,if_true] using h⟩
    simp [choice,lead,dx,ex,w,hd]
    exact ⟨by simpa only [w,if_false] using h,self _⟩
  by_cases he : x+y=25+e
  · have h := split_case ok pe pd (Ne.symm ne) other one he
    simp only [Nat.add_comm e d] at h
    by_cases w : 6 < x-(d+e)
    · simp [choice,lead,dx,ex,w,hd]
      exact ⟨by simpa only [w,if_true] using h,self _⟩
    simp [choice,lead,dx,ex,w,hd]
    exact ⟨self _,by simpa only [w,if_false] using h⟩
  have same : (route x y d e).x=(route x y e d).x ∧
      (route x y d e).y=(route x y e d).y := by
    rw [output ok.2.1 ok.2.2.2.1 one pe.1 ne,
      output ok.2.1 ok.2.2.2.1 other pd.1 (Ne.symm ne)]
    simp [hd,he,Nat.add_comm e d]
  simp only [choice]
  split
  · exact ⟨self _,Or.inl same⟩
  exact ⟨Or.inl ⟨same.1.symm,same.2.symm⟩,self _⟩

theorem rivals {r : Result} (ok : live x y) (pd : Die d) (pe : Die e)
    (valid : r ∈ moves (board n (x,y)) d e) :
    ∃ u, r=pack n u ∧ Preferred (choice x y (d,e)) u := by
  have forms := (two n y ok.2.1 pd pe).mp valid
  by_cases eq : d=e
  · subst e
    refine ⟨route x y d d,forms.elim And.left And.left,?_⟩
    simp only [choice]
    split <;> exact self _
  rw [priority y ok.1 eq,priority y ok.1 (Ne.symm eq)] at forms
  rcases forms with ⟨rfl,rank⟩|⟨rfl,rank⟩
  · refine ⟨_,rfl,?_⟩
    by_cases h : d<x ∧ e<x
    · exact (optional ok pd pe eq h.1 h.2).1
    have sel : lead x y d e = true := by
      unfold lead
      split
      · exact decide_eq_true (by omega)
      split
      · rfl
      omega
    simpa only [choice,sel,if_true] using self (route x y d e)
  refine ⟨_,rfl,?_⟩
  by_cases h : d<x ∧ e<x
  · exact (optional ok pd pe eq h.1 h.2).2
  have sel : lead x y d e ≠ true := by
    unfold lead
    split
    · exact fun hyp => by have := of_decide_eq_true hyp; omega
    omega
  simp only [choice,if_neg sel]
  exact self _

#print axioms rivals
end DoubleSix.Lone
