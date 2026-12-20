import DoubleSix.Exact

/-! Pure executable actions. On a tied checker choice prefer the first
listed play. Tied cube decisions prefer rolling and passing respectively.
The proofs identify the actual choices of the real saddle selectors. -/
namespace DoubleSix.Strategy
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena DoubleSix.Executable

variable {X Y : Type}

theorem best_pick (t : Bool) (f : X → ℚ) (g : Y → ℝ) (p : X → Y)
    (hf : ∀ x, (f x : ℝ) = g (p x)) (x : X) (l : List X) :
    p (best t f x l) =
      pick (greedy true g) (greedy false g) (tree t (p x) (l.map p)) := by
  induction l with
  | nil => rfl
  | cons y ys ih =>
    have e := best_correct t f g p hf x ys
    cases t <;>
      simp only [List.map_cons,tree,Bool.false_eq_true,if_true,if_false,pick,greedy,fold,
        best,prefer,decide_eq_true_eq,← e,← hf,Rat.cast_le]
    all_goals split <;> first | exact ih | rfl

variable {C : Type} (r : Rewards C) (v : Vector C) (s : State C)

def passes : Bool :=
  prefer (!s.2.1) (r.pass s.2.1 s.2.2) (roll r v s (r.accepted s.2.1 s.2.2))

def response : ℚ :=
  let b := r.pass s.2.1 s.2.2
  let d := roll r v s (r.accepted s.2.1 s.2.2)
  if s.2.1 then max b d else min b d

def offers : Bool :=
  r.canOffer s.2.1 s.2.2 && !prefer s.2.1 (roll r v s s.2.2) (response r v s)

theorem legal (h : offers r v s = true) : r.canOffer s.2.1 s.2.2 = true :=
  (Bool.and_eq_true _ _ |>.mp h).1

noncomputable def passPlan : Plan (layout C) s := .inl (r.pass s.2.1 s.2.2)
noncomputable def takePlan : Plan (layout C) s :=
  .inr (choices (terms r) s (r.accepted s.2.1 s.2.2))

noncomputable def reply : Choice (Plan (layout C) s) :=
  if s.2.1 then .high (.leaf (passPlan r s)) (.leaf (takePlan r s))
  else .low (.leaf (passPlan r s)) (.leaf (takePlan r s))

noncomputable def resultingPlan : Plan (layout C) s :=
  if offers r v s then if passes r v s then passPlan r s else takePlan r s
  else .inr (choices (terms r) s s.2.2)

theorem pass_correct :
    passes r v s = greedy s.2.1 (post _ (embed v)) (.leaf (passPlan r s)) (.leaf (takePlan r s)) := by
  have p : post _ (embed v) (passPlan r s) = (r.pass s.2.1 s.2.2 : ℝ) := rfl
  have d : post _ (embed v) (takePlan r s) =
      (roll r v s (r.accepted s.2.1 s.2.2) : ℝ) := (roll_correct _ _ _ _).symm
  simp only [passes,greedy,fold,p,d]
  cases s.2.1 <;> simp [prefer]

theorem response_correct : (response r v s : ℝ) = fold (post _ (embed v)) (reply r s) := by
  have p : post _ (embed v) (passPlan r s) = (r.pass s.2.1 s.2.2 : ℝ) := rfl
  have d : post _ (embed v) (takePlan r s) =
      (roll r v s (r.accepted s.2.1 s.2.2) : ℝ) := (roll_correct _ _ _ _).symm
  simp only [response,reply]
  split <;> simp [fold,p,d]

theorem plan_correct :
    resultingPlan r v s =
      pick (greedy true (post _ (embed v))) (greedy false (post _ (embed v))) (game (terms r) s) := by
  have a := pass_correct r v s
  have d := response_correct r v s
  have l := roll_correct r v s s.2.2
  let A := Choice.leaf (X := Plan (layout C) s)
    (Sum.inr (choices (terms r) s s.2.2))
  have eq : game (terms r) s =
      if r.canOffer s.2.1 s.2.2 then
        if s.2.1 then .low A (reply r s) else .high A (reply r s)
      else A := by
    unfold game reply
    dsimp only [terms]
    split
    · split <;> rfl
    · rfl
  rw [eq,resultingPlan,offers]
  by_cases e : r.canOffer s.2.1 s.2.2 = true
  · simp only [e,Bool.true_and,if_true]
    cases t : s.2.1 <;>
      simp only [t] at a <;>
      simp only [if_true,Bool.false_eq_true,if_false,pick]
    all_goals
      simp only [greedy,A,fold,← d,← l,prefer,Bool.false_eq_true,if_false,if_true,
        Rat.cast_le,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
      split
      · rw [reply]
        simp only [t,if_true,Bool.false_eq_true,if_false,pick,← a]
      · rename_i h
        rw [if_pos (not_not.mp h)]
        rfl
  · simp [e, A,pick]

theorem checker_correct (c : C) (d : Roll) :
    next (terms r) s c d (checker r v s c d) =
      pick (greedy true (pay _ (embed v))) (greedy false (pay _ (embed v)))
        (choices (terms r) s c d) :=
  best_pick _ _ _ _ (after_correct r v s c d) (base s d) _

theorem best_checker (c : C) (d : Roll) (m : Plays s d) :
    let f := pay _ (embed v)
    let best := next (terms r) s c d (checker r v s c d)
    let other := next (terms r) s c d m
    if s.2.1 then f best ≤ f other else f other ≤ f best := by
  dsimp only
  rw [← after_correct,Executable.checker_correct]
  exact (all_actions _ _ _ _ _).2 m

#print axioms best_checker
#print axioms plan_correct
end DoubleSix.Strategy

namespace DoubleSix.Exact
open DoubleSix.Full DoubleSix.Arena DoubleSix.Executable DoubleSix.Enumerate
open DoubleSix.Rules

variable {k : ℕ} (r : Rewards (Capped k)) (size : Fifteen) (s : State (Capped k))

def double := Strategy.offers r (solve r size) s
def decline := Strategy.passes r (solve r size) s
def play (c : Capped k) (d : Roll) := checker r (solve r size) s c d

theorem pre_optimal :
    Strategy.resultingPlan r (solve r size) s =
      pick (greedy true (post _ (value _ (game (terms r)))))
        (greedy false (post _ (value _ (game (terms r))))) (game (terms r) s) := by
  rw [Strategy.plan_correct,solve_correct]

theorem checker_optimal (c : Capped k) (d : Roll) :
    next (terms r) s c d (play r size s c d) =
      pick (greedy true (pay _ (value _ (game (terms r)))))
        (greedy false (pay _ (value _ (game (terms r)))))
        (choices (terms r) s c d) := by
  rw [play,Strategy.checker_correct,solve_correct]

theorem reply_optimal :
    decline r size s =
      greedy s.2.1 (post _ (value _ (game (terms r))))
        (.leaf (Strategy.passPlan r s)) (.leaf (Strategy.takePlan r s)) := by
  rw [decline,Strategy.pass_correct,solve_correct]

#print axioms pre_optimal
#print axioms checker_optimal
#print axioms reply_optimal
end DoubleSix.Exact
