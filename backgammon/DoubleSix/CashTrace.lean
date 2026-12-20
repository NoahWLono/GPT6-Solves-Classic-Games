import DoubleSix.CashRoute

/-! Return a complete legal checker path and its resulting board.
The same route lemma also covers a roll/offer or pass/take decision. -/
namespace DoubleSix.Cash.Code
open DoubleSix.Enumerate (Fifteen)
open DoubleSix.Unlimited DoubleSix.Full DoubleSix.Rules
open DoubleSix.Bear (rolls)
variable (j : Bool) (size : Fifteen) (s : Node) (r : Roll) (c : Mode)

def play : Plays s r :=
  (controller j size s.2.1).leaf c (after j s r) (base s r)
    (moves s.1.val r.1 r.2).attach

theorem legal_play : Turn s.1.val r.1 r.2 (play j size s r c).val :=
  (moves_iff _ _ _ _).mp (play j size s r c).property

theorem play_route :
    Route s.2.1 (actor j size s.2.1) c (real (checker j s r))
      (real (after j s r (play j size s r c))) :=
  (controller j size s.2.1).route c (actions j size s.2.1 c)
    (after j s r) (base s r) (moves s.1.val r.1 r.2).attach

theorem route_value (i : Bool) {t u : Raw Node}
    (h : Route i (actor j size i) none (real t) (real u))
    (ok : Board.Phase j (real t)) :
    price j size i u = price j size i t := by
  suffices (price j size i u : ℝ) = (price j size i t : ℝ) by exact_mod_cast this
  rw [price,price,eval_cast,eval_cast]
  let w := (sound j size i).proof (sound j size i).complete
  exact h.optimal w (Board.ready w ok)

theorem play_value (ok : r ∈ rolls) :
    price j size s.2.1 (after j s r (play j size s r none)) =
    price j size s.2.1 (checker j s r) :=
  route_value _ _ _ (play_route j size s r none) (by rw [checker_eq]; exact .played _ _ ok)

def branch (i : Bool) (c : Mode) (l r : Raw Node) :=
  if (controller j size i).choose c (.fork i l r) then l else r

theorem branch_route (i : Bool) (c : Mode) (l r : Raw Node) :
    Route i (actor j size i) c (real (.fork i l r)) (real (branch j size i c l r)) := by
  have mem (d : Bool) : (actor j size i).update c (real (.fork i l r)) d = c :=
    (actions j size i c (.fork i l r) d).2.symm.trans
      ((controller j size i).unchanged c l r d)
  have eq := (actions j size i c (.fork i l r) true).1.symm
  rw [branch]
  split
  next h =>
    rw [h] at eq
    exact .left eq (mem _) (.stop _)
  next h =>
    rw [Bool.eq_false_iff.mpr h] at eq
    exact .right eq (mem _) (.stop _)

def pre := if mayOffer s then branch j size s.2.1 c (roll j s) (offer j s) else roll j s
def reply := branch j size (!s.2.1) c (.pay (if s.2.1 then -1 else 1))
  (.raise (roll j (afterTake s)))

theorem pre_route :
    Route s.2.1 (actor j size s.2.1) c (real (compile j s)) (real (pre j size s c)) := by
  by_cases h : mayOffer s
  · rw [compile,pre,if_pos h,if_pos h]
    exact branch_route _ _ _ _ _ _
  rw [compile,pre,if_neg h,if_neg h]
  exact .stop _

theorem reply_route : Route (!s.2.1) (actor j size (!s.2.1)) c
    (real (offer j s)) (real (reply j size s c)) :=
  branch_route _ _ _ _ _ _

theorem pre_value : price j size s.2.1 (pre j size s none) = price j size s.2.1 (compile j s) :=
  route_value _ _ _ (pre_route _ _ _ _) (by rw [compile_eq]; exact .pre _)

theorem reply_value (ok : mayOffer s) :
    price j size (!s.2.1) (reply j size s none) = price j size (!s.2.1) (offer j s) :=
  route_value _ _ _ (reply_route _ _ _ _) (by rw [offer_eq]; exact .offered _ ok)

#print axioms legal_play
#print axioms play_route
#print axioms play_value
#print axioms pre_value
#print axioms reply_value
end DoubleSix.Cash.Code
