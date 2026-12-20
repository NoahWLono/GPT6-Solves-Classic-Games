import DoubleSix.BarBoundary
import DoubleSix.LastPrefix
import DoubleSix.Threshold

/-! A reachable five-made-point position with two checkers on the bars,
one per player. Every die in the last turn is tested by the full filter. -/
namespace DoubleSix.Standoff
open DoubleSix.Rules DoubleSix.Full DoubleSix.Money DoubleSix.Unlimited

def history : List ((Nat × Nat) × Path) := [
  ((6, 5),[(6, 24), (5, 18)]),
  ((6, 5),[(6, 24), (5, 18)]),
  ((6, 5),[(6, 24), (5, 18)]),
  ((6, 4),[(6, 24), (4, 18)]),
  ((6, 5),[(6, 13), (5, 13)]),
  ((6, 5),[(6, 13), (5, 13)]),
  ((6, 5),[(6, 13), (5, 13)]),
  ((6, 5),[(6, 13), (5, 13)]),
  ((3, 2),[(3, 13), (2, 10)]),
  ((3, 5),[(3, 13), (5, 13)]),
  ((4, 5),[(4, 6), (5, 6)]),
  ((4, 5),[(4, 6), (5, 6)]),
  ((4, 5),[(4, 6), (5, 6)]),
  ((4, 5),[(4, 6), (5, 6)]),
  ((4, 5),[(4, 7), (5, 8)]),
  ((4, 5),[(4, 7), (5, 8)]),
  ((4, 3),[(4, 8), (3, 8)]),
  ((4, 3),[(4, 8), (3, 8)]),
  ((4, 3),[(4, 8), (3, 8)]),
  ((4, 3),[(4, 8), (3, 8)]),
  ((2, 4),[(2, 13), (4, 13)]),
  ((6, 1),[(6, 25), (1, 10)]),
  ((6, 5),[(6, 25), (5, 11)])]

def prior : Board := ([25, 25, 9, 5, 4, 5, 4, 3, 3, 1, 2, 1, 2, 7, 8], [6, 19, 9, 5, 4, 5, 4, 3, 3, 1, 2, 1, 2, 7, 8])
def endBoard : Board := ([25, 19, 9, 5, 4, 5, 4, 3, 3, 1, 2, 1, 2, 7, 8], [19, 25, 9, 5, 4, 5, 4, 3, 3, 1, 2, 1, 2, 7, 8])

def setMen : Side := [1,1,2,2,3,3,4,4,5,5,7,8,9,19,25]

def pos : Position := ⟨(setMen,setMen),by
  refine ⟨by decide +kernel,?_,by decide +kernel⟩
  exact fun _ _ => Or.inl ⟨6,by decide +kernel⟩⟩

theorem five : Dance.Five pos := ⟨rfl,by decide +kernel,by decide +kernel⟩

theorem opened : history.length = 23 ∧ history.head? = some ((6,5),[(6,24),(5,18)]) :=
  by decide +kernel

set_option maxRecDepth 8192 in
theorem first : Last.replay (start,start) history = some prior := by decide +kernel

set_option maxRecDepth 4096 in
theorem endTurn : ([(6,25)],endBoard.swap) ∈ moves prior 6 1 := by decide +kernel

theorem append {b v w : Board} (h : Reach b v) (t : Reach v w) : Reach b w := by
  induction h with
  | refl => exact t
  | step a m _ ih => exact .step a m (ih t)

theorem reached : Reach (start,start) endBoard :=
  append (Last.replay_reach first)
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
end DoubleSix.Standoff
