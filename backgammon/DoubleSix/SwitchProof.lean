import DoubleSix.SwitchCheck
import DoubleSix.HomeProof

/-! A strict change of checker move in standard post-Crawford play. -/
namespace DoubleSix.Endgame.Switch
open DoubleSix.Rules DoubleSix.Rules.Race DoubleSix.Full DoubleSix.Arena DoubleSix.Post
open DoubleSix.Bear (rolls)
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

def board : Board :=
  ([3,3,3,3] ++ List.replicate 11 0,[1,1,1,4] ++ List.replicate 11 0)

def initial : Position := by
  refine ⟨board,?_,?_,?_⟩
  · unfold Valid; decide +kernel
  · exact fun h => (show 25 ∉ board.1 by decide +kernel) h |>.elim
  · unfold finished active; decide +kernel

theorem layout_ok : At book.toChart initial mover waiting := by
  constructor
  · unfold apart; decide +kernel
  · unfold Late.Off; decide +kernel
  · decide +kernel
  · decide +kernel

def ones : Roll := (1,1)
theorem dice_ok : ones ∈ rolls := by decide +kernel

abbrev Move := {y // y ∈ moves board 1 1}

def bear : Move :=
  ⟨([(1,3),(1,2),(1,1),(1,3)],([2,0,3,3] ++ List.replicate 11 0,board.2)),by decide +kernel⟩

def spread : Move :=
  ⟨([(1,3),(1,3),(1,3),(1,3)],([2,2,2,2] ++ List.replicate 11 0,board.2)),by decide +kernel⟩

def startState (e : Nat) : State (Capped e) := (initial,false,none)

variable {e k : Nat}

/-- The match win probability of the trailer after playing a legal move
on this roll. Turn the cube on the accepted branch only. -/
noncomputable def chance (pos : 0 < e) (taken : Bool) (m : Move) : ℝ :=
  (1 + pay _ (matchValue e score)
    (next (gameTerms e) (startState e) (if taken then paid pos else none) ones m))/2

def cost (taken : Bool) (k : Nat) :=
  if taken then book.win waiting k else book.lead waiting k

theorem prices (pos : 0 < e) (m : Move) (hk : k ∈ [16,17,18,19])
    (rep : Repr book.toChart m.val.2.1 k) (taken : Bool) :
    chance pos taken m = (11664 - (cost taken k:ℝ))/11664 := by
  have nz : k ≠ 0 := by simp at hk; omega
  have known : book.known waiting k := by
    have all : ∀ i ∈ [16,17,18,19], book.known waiting i := by decide +kernel
    exact all _ hk
  have live : ¬finished m.val.2.swap := mt (done (s:=startState e) (r:=ones) (m:=m) rep).mp nz
  obtain ⟨u,_⟩ := shift (s:=startState e) (r:=ones) (m:=m) layout_ok dice_ok rep live
  have a := Book.sound pos verified known u
  let z := child (s:=startState e) (r:=ones) m live
  have mark : matchValue e score (z,true,if taken then paid pos else none) =
      book.mark true (cost taken k) := by
    cases taken
    · exact a.2
    exact a.1 true
  unfold chance
  simp only [next,dif_neg live,pay,Sum.elim_inr]
  change (1 + matchValue e score (z,true,if taken then paid pos else none))/2 = _
  rw [mark,Book.mark,show book.h = 5832 from rfl]
  norm_num [sign]
  ring

theorem bear_price (pos : 0 < e) :
    chance pos true bear = 1289/5832 ∧ chance pos false bear = 1/6 := by
  have u := prices pos bear (k:=19) (by decide +kernel) (by decide +kernel)
  rw [u true,u false,show cost true 19 = 9086 by decide +kernel,
    show cost false 19 = 9720 by decide +kernel]
  norm_num

theorem spread_price (pos : 0 < e) :
    chance pos true spread = 1115/5832 ∧ chance pos false spread = 3/16 := by
  have u := prices pos spread (k:=16) (by decide +kernel) (by decide +kernel)
  rw [u true,u false,show cost true 16 = 9434 by decide +kernel,
    show cost false 16 = 9477 by decide +kernel]
  norm_num

theorem switch (pos : 0 < e) (m : Move) :
    chance pos true m ≤ chance pos true bear ∧
    chance pos false m ≤ chance pos false spread ∧
    (chance pos true m + 29/972 ≤ chance pos true bear ∨
      chance pos false m + 1/48 ≤ chance pos false spread) := by
  obtain ⟨k,hk,rep⟩ := forward (s:=startState e) layout_ok dice_ok start m
  change k ∈ book.menu mover (1,1) at hk
  rw [after_ones] at hk
  have f := prices pos m hk rep
  have small : ∀ i ∈ [16,17,18,19], 9086 ≤ cost true i ∧ 9477 ≤ cost false i ∧
      (9434 ≤ cost true i ∨ 9720 ≤ cost false i) := by decide +kernel
  obtain ⟨a,b,c⟩ := small k hk
  rw [f true,f false,(bear_price pos).1,(spread_price pos).2]
  have x : (9086:ℝ) ≤ cost true k := by exact_mod_cast a
  have y : (9477:ℝ) ≤ cost false k := by exact_mod_cast b
  refine ⟨by linarith only [x],by linarith only [y],?_⟩
  rcases c with l|r
  · have t : (9434:ℝ) ≤ cost true k := by exact_mod_cast l
    left; linarith only [t]
  have t : (9720:ℝ) ≤ cost false k := by exact_mod_cast r
  right; linarith only [t]

#print axioms switch
end DoubleSix.Endgame.Switch
