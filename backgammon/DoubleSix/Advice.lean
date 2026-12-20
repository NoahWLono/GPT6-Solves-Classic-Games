import DoubleSix.Realize

/-! Incorporate an explicit checker-play prescription where there
is no offer. Greedy selectors extend the prescription outside its
certified domain. The security theorem allows randomized deviations
chosen separately after each history. -/
namespace DoubleSix.Realize
noncomputable section
open DoubleSix.Full DoubleSix.Arena
open DoubleSix.Bear (rolls)
variable {C : Type} [Fintype C]

structure Advice (r : Terms C) where
  applies : State C → Prop
  checker : ∀ s : State C, ∀ d, Plays s d
  no_offer : ∀ s, applies s → r.canOffer s.2.1 s.2.2 = false
  best : ∀ s, applies s → ∀ d ∈ rolls,
    fold (pay _ (value _ (game r))) (choices r s s.2.2 d) =
    pay _ (value _ (game r)) (next r s s.2.2 d (checker s d))

namespace Advice
variable {r : Terms C} (plan : Advice r)

open Classical in
def player (j : Bool) : Policy (layout C) where
  pre := (optimal _ (value _ (game r)) (!j)).pre
  postRoll s a d := if plan.applies s ∧ s.2.1=j then
    find (next r s s.2.2 d (plan.checker s d))
    else (optimal _ (value _ (game r)) (!j)).postRoll s a d

theorem selected (s : State C) (h : plan.applies s) (p q : Policy (layout C))
    (eq : if s.2.1 then q=plan.player true else p=plan.player false)
    (a : Plan (layout C) s) (d : Rules.Roll) :
    pick (p.postRoll s a d) (q.postRoll s a d) (choices r s s.2.2 d) =
      next r s s.2.2 d (plan.checker s d) := by
  apply realizes
  cases e : s.2.1 <;>
    simp only [At,e,if_true,Bool.false_eq_true,if_false] at eq ⊢ <;>
    simp only [eq,player,h,e,and_self,if_true]

theorem settled (s : State C) (h : plan.applies s) (p q : Policy (layout C))
    (eq : if s.2.1 then q=plan.player true else p=plan.player false) :
    T _ (pairGame _ (game r) p q) (value _ (game r)) s = value _ (game r) s := by
  let v := value _ (game r)
  let a : Plan (layout C) s := .inr (choices r s s.2.2)
  have g : game r s = .leaf a := by
    simp only [game,plan.no_offer s h,Bool.false_eq_true,if_false,a]
  refine Eq.trans ?_ (congrFun (equation _ (game r)) s)
  have ht : ∀ d ∈ rolls, pay _ v
        (pick (p.postRoll s a d) (q.postRoll s a d) (choices r s s.2.2 d)) =
        fold (pay _ v) (choices r s s.2.2 d) := by
    intro d m
    rw [plan.selected s h p q eq]
    exact (plan.best s h d m).symm
  simp only [T,pairGame,g,fold,pick]
  change (rolls.map fun d => pay _ v
        (pick (p.postRoll s a d) (q.postRoll s a d) (choices r s s.2.2 d))).sum / 36 =
    (rolls.map fun d => fold (pay _ v) (choices r s s.2.2 d)).sum / 36
  rw [List.map_congr_left ht]

theorem safe_high (q : Policy (layout C)) (s : State C) :
    value _ (game r) s ≤ T _ (pairGame _ (game r) (plan.player false) q) (value _ (game r)) s := by
  by_cases h : plan.applies s ∧ s.2.1=false
  · exact (plan.settled s h.1 _ _ (by simp [h.2])).ge
  have step := high_step _ (game r) _ q rfl s
  simpa only [T,pairGame,choosePlan,player,Bool.not_false,if_neg h] using step

theorem safe_low (p : Policy (layout C)) (s : State C) :
    T _ (pairGame _ (game r) p (plan.player true)) (value _ (game r)) s ≤ value _ (game r) s := by
  by_cases h : plan.applies s ∧ s.2.1=true
  · exact (plan.settled s h.1 _ _ (by simp [h.2])).le
  have step := low_step _ (game r) p _ rfl s
  simpa only [T,pairGame,choosePlan,player,Bool.not_true,if_neg h] using step

theorem security (s : State C) (y : ℝ) :
    (LimitReward _ (game r) (fun _ q => q=plan.player true) s y → y ≤ value _ (game r) s) ∧
    (LimitReward _ (game r) (fun p _ => p=plan.player false) s y → value _ (game r) s ≤ y) := by
  constructor
  · intro h
    have z := security_limit _ (game r) _ (a:=-1) (v:=value _ (game r))
      (fun p q e t => by rw [e]; simpa using plan.safe_low p t) h
    linarith
  intro h
  have z := security_limit _ (game r) _ (a:=1) (v:=value _ (game r))
    (fun p q e t => by rw [e]; simpa using plan.safe_high q t) h
  simpa using z

#print axioms selected
#print axioms security
end Advice
end
end DoubleSix.Realize
