import DoubleSix.LoneTurn

/-! The legality and geometry of the two-order rule. Only certain
pairs of values ever need comparison to prove its optimality. -/
namespace DoubleSix.Lone
open DoubleSix.Rules
open DoubleSix.Last (board)

variable {x y d e : Nat}

theorem paths (y : Nat) (xp : 0 < x) (ne : d ≠ e) :
    (route x y d e).path = if x ≤ d then [(d,x)] else [(d,x),(e,x-d)] := by
  have hn := Nat.ne_of_gt xp
  by_cases z : x ≤ d
  · simp [route,word,ne,play,hn,z,Nat.sub_eq_zero_of_le z]
  simp [route,word,ne,play,hn,z,show x-d ≠ 0 by omega]

theorem priority (y : Nat) (xp : 0 < x) (ne : d ≠ e) :
    noWorse (route x y d e).path (route x y e d).path ↔
      d<x ∨ (x≤e ∧ e≤d) := by
  rw [paths y xp ne,paths y xp (Ne.symm ne)]
  by_cases a : x ≤ d <;> by_cases b : x ≤ e <;>
    simp [noWorse,a,b] <;> omega

theorem legal (n : Nat) (ok : live x y) (pd : Die d) (pe : Die e) :
    pack n (choice x y (d,e)) ∈ moves (board n (x,y)) d e := by
  rw [two n y ok.2.1 pd pe]
  by_cases eq : d=e
  · subst e
    unfold choice
    split <;> exact Or.inl ⟨rfl,by simp [noWorse]⟩
  rw [priority y ok.1 eq,priority y ok.1 (Ne.symm eq)]
  simp only [choice]
  split
  · rename_i g
    left
    refine ⟨rfl,?_⟩
    unfold lead at g
    split at g
    · exact Or.inr (of_decide_eq_true g)
    omega
  rename_i g
  right
  refine ⟨rfl,?_⟩
  unfold lead at g
  split at g
  · rename_i le
    have a : ¬(x≤e ∧ e≤d) := fun h => g (decide_eq_true h)
    omega
  split at g
  · contradiction
  omega

theorem output (_u : x ≤ 25) (v : y ≤ 25) (a : d < x) (p : 0 < e) (ne : d ≠ e) :
    route x y d e =
      ⟨[(d,x),(e,x-d)], x-(d+e), if x+y=25+d ∨ x+y=25+(d+e) then 25 else y⟩ := by
  have xp : x ≠ 0 := by omega
  have ap : x-d ≠ 0 := by omega
  simp only [route,word,ne,if_false,play,xp,ap,Nat.sub_sub]
  have f : hit x y d = if x+y=25+d then 25 else y := by
    unfold hit
    split <;> split <;> omega
  rw [f]
  by_cases c : x+y=25+d
  · simp only [if_pos c,if_pos (Or.inl c : x+y=25+d ∨ x+y=25+(d+e)),hit]
    split <;> rfl
  rw [if_neg c]
  unfold hit
  split <;> split <;> first | rfl | congr 1; omega

/-- The two successor states in a nonterminal choice between hitting
and passing. The last die has size 25-(z+y). -/
def Comparison (z y : Nat) : Prop := 0 < z ∧ z ≤ 22 ∧ 0 < y ∧ 19 ≤ z+y ∧ z+y ≤ 24

def Preferred (u v : Route) : Prop :=
  (u.x=v.x ∧ u.y=v.y) ∨ (u.x=0 ∧ v.x=0 ∧ 19≤u.y ∧ 19≤v.y) ∨
  ∃ z r, Comparison z r ∧ u.x=z ∧ v.x=z ∧
    ((6<z ∧ u.y=25 ∧ v.y=r) ∨ (z≤6 ∧ u.y=r ∧ v.y=25))

theorem self (u : Route) : Preferred u u := Or.inl ⟨rfl,rfl⟩

theorem split_case (ok : live x y) (pd : Die d) (pe : Die e) (ne : d≠e)
    (one : d<x) (two' : e<x) (hit1 : x+y=25+d) :
    let a := route x y d e
    let b := route x y e d
    Preferred (if 6<x-(d+e) then a else b) (if 6<x-(d+e) then b else a) := by
  obtain ⟨_,ux,yp,uy,_⟩ := ok
  obtain ⟨dp,du⟩ := pd
  obtain ⟨ep,eu⟩ := pe
  rw [output ux uy one ep ne,output ux uy two' dp (Ne.symm ne)]
  have no : ¬(x+y=25+e ∨ x+y=25+(e+d)) := by omega
  simp only [if_pos (Or.inl hit1 : x+y=25+d ∨ x+y=25+(d+e)),if_neg no]
  simp only [Nat.add_comm e d]
  by_cases finish : x-(d+e)=0
  · simp only [if_neg (show ¬6<x-(d+e) by omega)]
    exact Or.inr (Or.inl ⟨finish,finish,by dsimp; omega,by dsimp; omega⟩)
  have comp : Comparison (x-(d+e)) y := by unfold Comparison; omega
  refine Or.inr (Or.inr ⟨_,_,comp,?_⟩)
  split
  · rename_i far
    exact ⟨rfl,rfl,Or.inl ⟨far,rfl,rfl⟩⟩
  rename_i close
  exact ⟨rfl,rfl,Or.inr ⟨by omega,rfl,rfl⟩⟩

#print axioms legal
#print axioms split_case
end DoubleSix.Lone
