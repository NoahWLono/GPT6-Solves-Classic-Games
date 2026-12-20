import DoubleSix.CashPlan

/-! Against arbitrary play the promised payoff is a lower Bellman
barrier for the controller with memory. -/
namespace DoubleSix.Cash.Witness
open Function
noncomputable section
variable {S D : Type} {G : Game S} {i : Bool} {a : S → ℝ}
variable (w : Witness G i a) (τ : Actor S D)

theorem lower : w.v ≤ a := w.low.trans w.high

theorem monitor_gain (l r : Tree S) (d : D)
    (strict : bell i a r < bell i a l → bell i a r < bell i w.v l)
    (base : bell i a l ≤ one i w.actor τ 2 (signed i) w.credit l none d) :
    min (bell i a l) (bell i a r) ≤
      one i w.actor τ 2 (signed i) w.credit l (monitor i a w.n l r) d := by
  rw [monitor]
  split
  next h =>
    exact min_le_of_right_le ((strict h).le.trans
      ((bell_mono i w.low _).trans (w.reserve τ w.n l d)))
  exact min_le_of_left_le base

theorem main_gain (t : Tree S) (h : preserves i a w.v t) (d : D) :
    bell i a t ≤ one i w.actor τ 2 (signed i) w.credit t none d := by
  induction t generalizing d with
  | pay _ | next _ => exact le_rfl
  | fork p l r x y =>
    have hl := x h.2.2.1
    have hr := y h.2.2.2
    simp only [bell,one,decideAt,actor,watch]
    by_cases e : p=i
    · simp only [if_pos e,play,pick]
      split
      next q =>
        rw [Prob.use_left,max_eq_left (same_choice w.lower h.1 q)]
        exact hl _
      next q =>
        rw [Prob.use_right,max_eq_right (same_choice w.lower h.2.1 (le_of_not_ge q))]
        exact hr _
    simp only [if_neg e,if_true,Bool.false_eq_true,if_false]
    apply Prob.lower
    · exact w.monitor_gain τ l r _ h.2.1 (hl _)
    rw [min_comm]
    exact w.monitor_gain τ r l _ h.1 (hr _)
  | toss p l r x y =>
    simp only [bell,one,actor,watch]
    exact p.mono (x h.1 _) (y h.2 _)
  | raise t ih =>
    simp only [bell,one,actor,watch]
    exact mul_le_mul_of_nonneg_left (ih h _) (by norm_num)

theorem gain (ok : Rules G) : w.credit ≤ run G i w.actor τ 2 (signed i) w.credit 1 := by
  intro s c d
  rcases c with _|(_|m)
  · exact (congrFun w.fixed s).ge.trans (w.main_gain τ _ (w.apart s) d)
  · exact w.stop_gain τ (ok.awards s) (ok.closed i s) d
  change ordinary G i (m+1) s ≤ _
  rw [ordinary,iterate_succ_apply']
  exact w.reserve τ m _ d

theorem height (ok : Rules G) (hi : ∀ s, a s ≤ 3) :
    (w.credit : Price S Mode D) ≤ (3:ℝ) • (1 : Price S Mode D) := by
  have le (n : ℕ) : ordinary G i n ≤ a := by
    have stay : (step G i)^[n] a = a := IsFixedPt.iterate w.fixed n
    have low : initial ≤ a := (ordinary_inc ok i (Nat.zero_le w.n)).trans w.high
    exact ((increasing G i).iterate n low).trans stay.le
  intro s c d
  change _ ≤ (3:ℝ)*1
  rw [mul_one]
  rcases c with _|k
  · exact hi s
  exact (le k s).trans (hi s)

#print axioms gain
end
end DoubleSix.Cash.Witness
