import DoubleSix.PipBound
import DoubleSix.Strategy

/-! Exact evaluation on every separated live position, for arbitrary
finite cube terms with rational terminal awards. No tail estimate is
needed for this subgame. -/
namespace DoubleSix.Rules.Race
open DoubleSix.Bear (rolls)
open DoubleSix.Arena DoubleSix.Full DoubleSix.Executable DoubleSix.Enumerate

instance (d : Nat) : Decidable (die d) := by unfold die; infer_instance
instance (b : Board) : Decidable (apart b) := by unfold apart; infer_instance

theorem pips : ∀ r ∈ rolls, die r.1 ∧ die r.2 := by decide +kernel

theorem disappears {k n : ℕ} {b : Board} {p : ℝ} (s : Survival k b p)
    (v : Valid n b) (a : apart b) (time : horizon b ≤ k) : p=0 := by
  induction s with
  | out => rfl
  | @cutoff b live =>
    have l := live_turns (Classical.byContradiction (fun no => live (.inl no)))
    have o := live_turns (Classical.byContradiction (fun no => live (.inr no)))
    unfold horizon at time; omega
  | @turn k b live f action ok _ ih =>
    have l : active b.1 := Classical.byContradiction fun no => live (.inl no)
    have o : active b.2 := Classical.byContradiction fun no => live (.inr no)
    have all : rolls.map f = rolls.map (fun _ => (0:ℝ)) := by
      apply List.map_congr_left; intro r hr
      have hd := pips r hr
      have next := decreases v a l o hd.1 hd.2 (ok r hr)
      exact ih r hr (valid_swap (turn_valid v (ok r hr))) next.2 (by omega)
    rw [all,constant_sum,mul_zero,zero_div]
  | mix _ _ _ _ _ ih jh => simp [ih v a time,jh v a time]

theorem exact_depth {C : Type} [Fintype C] (r : Rewards C) (s : State C)
    {k : ℕ} (sep : apart s.1.val) (time : horizon s.1.val ≤ k) (z : ℚ) :
    embed (evaluate r k z) s = value _ (game (terms r)) s := by
  let g := game (terms r)
  obtain ⟨p,surv,h⟩ := dependence _ g (fun _ => (z:ℝ)) (value _ g) k s
  have eq := disappears surv s.1.property.1 sep time
  have fixed : (T _ g)^[k] (value _ g) = value _ g :=
    Function.iterate_fixed (equation _ g) k
  rw [eq,mul_zero,fixed,abs_nonpos_iff,sub_eq_zero] at h
  rw [exact_iterate]; exact h

theorem home_depth {C : Type} [Fintype C] (r : Rewards C) (s : State C)
    (one : ∀ p ∈ s.1.val.1, p ≤ 6) (two : ∀ p ∈ s.1.val.2, p ≤ 6) (z : ℚ) :
    embed (evaluate r 65 z) s = value _ (game (terms r)) s := by
  apply exact_depth
  · intro p h q k
    have := one p h; have := two q k; omega
  · have le := turns_home one s.1.property.1.1.le
    unfold horizon; omega

variable {k : ℕ} (r : Rewards (Capped k)) (size : Fifteen) (s : State (Capped k))

def chart : Vector (Capped k) := fun t =>
  if apart t.1.val then evaluate r (horizon t.1.val) 0 t else Exact.solve r size t

theorem chart_correct : embed (chart r size) = value _ (game (terms r)) := by
  funext t
  by_cases a : apart t.1.val
  · simp only [embed,chart,if_pos a]
    exact exact_depth r t a le_rfl 0
  · simp only [embed,chart,if_neg a]
    exact congrFun (Exact.solve_correct r size) t

def double := Strategy.offers r (chart r size) s
def decline := Strategy.passes r (chart r size) s
def play (c : Capped k) (d : Roll) := checker r (chart r size) s c d

theorem pre_optimal :
    Strategy.resultingPlan r (chart r size) s =
      pick (greedy true (post _ (value _ (game (terms r)))))
        (greedy false (post _ (value _ (game (terms r))))) (game (terms r) s) := by
  rw [Strategy.plan_correct,chart_correct]

theorem checker_optimal (c : Capped k) (d : Roll) :
    next (terms r) s c d (play r size s c d) =
      pick (greedy true (pay _ (value _ (game (terms r)))))
        (greedy false (pay _ (value _ (game (terms r)))))
        (choices (terms r) s c d) := by
  rw [play,Strategy.checker_correct,chart_correct]

theorem reply_optimal :
    decline r size s =
      greedy s.2.1 (post _ (value _ (game (terms r))))
        (.leaf (Strategy.passPlan r s)) (.leaf (Strategy.takePlan r s)) := by
  rw [decline,Strategy.pass_correct,chart_correct]

#print axioms pre_optimal
#print axioms checker_optimal
#print axioms reply_optimal
#print axioms home_depth
#print axioms exact_depth
end DoubleSix.Rules.Race
