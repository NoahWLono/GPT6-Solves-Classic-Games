import DoubleSix.Duplex

/-! Comparison with live offers in both games. A right-hand minimizing
offer may be matched on the left, and a left-hand maximizing offer can
either be matched on the right or answered with a take for comparison. -/
namespace DoubleSix.Coordinate
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Transport
open Function Filter Topology

variable {X Y : Type}

def Twin (r : Terms X) (t : Terms Y) (R : X → Y → Prop) (u v : Units) : Prop :=
  Compare (quiet r) (quiet t) R u v ∧
  (∀ {c d}, R c d → t.canOffer true d = true →
    r.canOffer true c = true ∧ u.eval (r.pass true c) ≤ v.eval (t.pass true d) ∧
      R (r.accepted true c) (t.accepted true d))

variable {r : Terms X} {t : Terms Y} {R : X → Y → Prop} {u v : Units}

section
variable (h : Twin r t R u v)
include h

theorem Twin.step {x y} (ord : Ordered R u v x y) :
    Ordered R u v (T _ (game r) x) (T _ (game t) y) := by
  intro c d cd b p
  cases p
  · exact h.1.step ord cd b false
  have direct : u.eval (roll r x b true c) ≤ v.eval (roll t y b true d) :=
    h.1.rolls ord cd b true
  rw [formula,formula]
  by_cases a : t.canOffer true d = true
  · obtain ⟨ok,price,kid⟩ := h.2 cd a
    rw [if_pos a,if_pos ok,if_pos rfl,if_pos rfl,u.low,v.low,u.high,v.high]
    exact min_le_min direct (max_le_max price (h.1.rolls ord kid b true))
  rw [if_neg a]
  split
  · rw [if_pos rfl,u.low]
    exact le_trans (min_le_left _ _) direct
  exact direct

theorem Twin.values [Fintype X] [Fintype Y] {i j : ℝ}
    (origin : u.eval i ≤ v.eval j) :
    Ordered R u v (value _ (game r)) (value _ (game t)) := by
  have steps (n : ℕ) : Ordered R u v
      ((T _ (game r))^[n] (fun _ => i)) ((T _ (game t))^[n] (fun _ => j)) := by
    induction n with
    | zero => exact fun _ _ _ => origin
    | succ n ih =>
      rw [iterate_succ_apply',iterate_succ_apply']
      exact h.step ih
  intro c d cd b p
  have x := tendsto_pi_nhds.mp (Stochastic.block_converges (contraction _ (game r)) (fun _ => i)) (b,p,c)
  have y := tendsto_pi_nhds.mp (Stochastic.block_converges (contraction _ (game t)) (fun _ => j)) (b,p,d)
  apply le_of_tendsto_of_tendsto ((x.const_mul u.a).add_const u.b) ((y.const_mul v.a).add_const v.b)
  apply Eventually.of_forall
  intro n
  simpa only [iterate_mul,Units.eval] using steps (1260*n) cd b p
end

variable {k m : ℕ} {r : Terms (Capped k)} {t : Terms (Capped m)}
    {R : Capped k → Capped m → Prop}

theorem Twin.opening (g : Twin r t R u v) {i j : ℝ}
    (origin : u.eval i ≤ v.eval j) (start : R none none) :
    u.eval (openingValue r) ≤ v.eval (openingValue t) := by
  have a := u.average (first r) Cube.opening Cube.opening_mass.2.1 (by decide)
  have b := v.average (first t) Cube.opening Cube.opening_mass.2.1 (by decide)
  norm_num at a b
  rw [openingValue,openingValue,a,b]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Bear.sum_mono
  intro z _
  exact g.1.choices (g.values origin) start initial (decide (z.1 < z.2)) z

#print axioms Twin.opening
end DoubleSix.Coordinate
