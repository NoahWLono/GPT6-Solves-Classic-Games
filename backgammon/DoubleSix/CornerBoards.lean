import DoubleSix.Reduced

/-! A reachable closed four-board endgame of the four-point variant.
Each player has borne off one checker. Only the owned cube is needed
for the counterexample. -/
namespace DoubleSix.Reduced.Corner
open DoubleSix.Reduced

inductive Place where
| barOne
| barTwo
| ace
| deuce
deriving DecidableEq, Repr
open Place

def board : Place → Board
| barOne => ((0,5),(0,1))
| barTwo => ((0,5),(0,2))
| ace => ((0,1),(0,2))
| deuce => ((0,2),(0,2))

def places := [barOne,barTwo,ace,deuce]

def asPlace (z : Board) : Option Place :=
  if terminal z then none else places.find? (fun t => decide (board t = z))

def menu (s : Place) (r : Roll) : List (Option Place) :=
  match s with
  | barOne | barTwo =>
    if r = (1,1) then [some barOne]
    else if r = (2,2) then [none]
    else
      let miss := if s=barOne then ace else deuce
      if (s=barOne) = (r.1=1) then [some barTwo,some miss]
      else [some miss,some barTwo]
  | ace => [none]
  | deuce => if r = (2,2) then [some deuce] else [none]

def audit_menu (s : Place) (r : Roll) : Bool :=
  let l := endpoints 1 (board s) r
  decide (l.map asPlace = menu s r) && l.all fun z =>
    match asPlace z with
    | none => decide (terminal z ∧ multiplier 1 false z.1 = 1)
    | some t => decide (z = board t)

theorem complete (s : Place) (r : Roll) (m : r ∈ rolls) : audit_menu s r = true := by
  simp only [rolls,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl <;> cases s <;> decide +kernel

theorem safe_places (s : Place) : legal 1 (board s) := by cases s <;> decide +kernel

/-- Relative cube right. A take makes the next roller the owner.
No automatic doubles are used on the opening. -/
inductive Right where
| centered | roller | opponent
deriving DecidableEq, Repr
open Right

def swap : Right → Right
| centered => centered
| roller => opponent
| opponent => roller

def chain (s : Board) (c : Right) (opening : Bool) :
    List (Roll × Bool × Board) → Board × Right → Prop
| [], goal => (s,c) = goal
| (r,accept,t)::tail, goal =>
  r ∈ rolls ∧ (opening = true → r.1 ≠ r.2) ∧
  (accept = true → opening = false ∧ c ≠ opponent) ∧
  t ∈ endpoints 1 s r ∧ legal 1 t ∧
  chain t (if accept then roller else swap c) false tail goal

def history : List (Roll × Bool × Board) :=
  [((1,2),false,((5,5),(1,3))),
   ((1,2),false,((3,5),(3,4))),
   ((2,2),false,((3,5),(0,1))),
   ((1,2),false,((0,5),(1,4))),
   ((1,2),false,((1,4),(0,2))),
   ((1,1),true,board barOne)]

theorem reachable : chain ((3,4),(3,4)) centered true history (board barOne,roller) := by
  simp only [history,chain]
  repeat' first | (apply And.intro) | (unfold clear)
  all_goals decide +kernel

#print axioms complete
#print axioms reachable
end DoubleSix.Reduced.Corner
