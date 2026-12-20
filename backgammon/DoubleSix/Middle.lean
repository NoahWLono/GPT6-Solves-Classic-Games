import DoubleSix.Standoff

/-! Reach the second symmetric test position from the standard opening.
A double hit near the end leaves the opponent able to enter only once. -/
namespace DoubleSix.Middle
open DoubleSix.Rules DoubleSix.Full DoubleSix.Money DoubleSix.Unlimited

def history : List ((Nat × Nat) × Path) := [
  ((5, 4),[(5, 8), (4, 8)]),
  ((6, 1),[(6, 24), (1, 18)]),
  ((5, 4),[(5, 25), (4, 20)]),
  ((3, 6),[(3, 17), (6, 24)]),
  ((6, 4),[(6, 24), (4, 18)]),
  ((3, 5),[(3, 18), (5, 13)]),
  ((6, 3),[(6, 24), (3, 18)]),
  ((6, 5),[(6, 13), (5, 13)]),
  ((6, 5),[(6, 13), (5, 13)]),
  ((2, 5),[(2, 8), (5, 8)]),
  ((6, 5),[(6, 13), (5, 13)]),
  ((4, 3),[(4, 8), (3, 8)]),
  ((4, 3),[(4, 7), (3, 8)]),
  ((4, 2),[(4, 8), (2, 7)]),
  ((2, 4),[(2, 7), (4, 8)]),
  ((5, 4),[(5, 6), (4, 6)]),
  ((5, 4),[(5, 6), (4, 6)]),
  ((5, 3),[(5, 6), (3, 6)]),
  ((5, 4),[(5, 6), (4, 6)]),
  ((1, 4),[(1, 13), (4, 6)]),
  ((6, 4),[(6, 25), (4, 16)])]

def prior : Board := ([25, 25, 2, 12, 3, 1, 2, 1, 5, 4, 5, 4, 3, 15, 14], [12, 19, 2, 1, 2, 1, 4, 5, 5, 3, 15, 14, 4, 3, 6])
def endBoard : Board := ([25, 12, 19, 2, 1, 2, 1, 4, 5, 5, 3, 15, 14, 4, 3], [19, 25, 2, 12, 3, 1, 2, 1, 5, 4, 5, 4, 3, 15, 14])

def setMen : Side := [1,1,2,2,3,3,4,4,5,5,12,14,15,19,25]

def pos : Position := ⟨(setMen,setMen),by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  exact fun _ _ => Or.inl ⟨6,by decide +kernel⟩⟩

theorem five : Dance.Five pos := ⟨rfl,by decide +kernel,by decide +kernel⟩

theorem opened : history.length = 21 ∧ history.head? = some ((5,4),[(5,8),(4,8)]) :=
  by decide +kernel

set_option maxRecDepth 8192 in
theorem first : Last.replay (start,start) history = some prior := by decide +kernel

set_option maxRecDepth 4096 in
theorem endTurn : ([(6,25)],endBoard.swap) ∈ moves prior 6 1 := by decide +kernel

theorem reached : Reach (start,start) endBoard :=
  Standoff.append (Last.replay_reach first)
    (.step (d:=6) (e:=1) (by decide) endTurn (.refl _))

set_option maxRecDepth 4096 in
theorem physical : Perm endBoard pos.val := by
  constructor <;> decide +kernel

theorem challenge (j : Bool) (x : Node → ℝ) (fx : F j x = x)
    (unique : ∀ y, F j y = y → y = x) :
    97*Dance.exit j x (Dance.theirs pos false) ≤ 86*Dance.exit j x (Dance.ours pos false) ∧
    Dance.exit j x (Dance.theirs pos false) ≤ 86/47 ∧
    Dance.exit j x (Dance.ours pos false) ≤ 97/47 :=
  ⟨Dance.limit j x five fx unique,Dance.thresholds j fx pos five unique⟩

#print axioms reached
#print axioms physical
#print axioms challenge
end DoubleSix.Middle
