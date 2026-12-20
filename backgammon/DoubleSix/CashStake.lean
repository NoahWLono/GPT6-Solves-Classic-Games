import DoubleSix.CashMonitor

/-! A uniform higher moment of the stakes with no dependence on
the time to absorption. Any locally verified price slack can be used. -/
namespace DoubleSix.Cash.Witness
noncomputable section
variable {S D : Type} {G : Game S} {i : Bool} {a : S → ℝ}
variable (w : Witness G i a) (τ : Actor S D) (q K : ℝ)

def funds_takes := ∀ s, (q/2)*K*(a s-step G i w.v s)+q*(3*q^w.n) ≤ K*(a s-w.v s)

theorem cost_takes (ok : Rules G) (lim : ∀ s, limited true (G s))
    (pq : 2 ≤ q) (pk : 0 ≤ K) (h : w.funds_takes q K) :
    run G i w.actor τ q abs (w.exposure q K) 1 ≤ w.exposure q K := by
  intro s c d
  cases c with
  | none =>
    refine (w.monitor_cost τ q K pq pk true _ (lim s) d).trans ?_
    change (q/2)*K*(step G i a s-step G i w.v s)+q*(3*q^w.n) ≤ K*(a s-w.v s)
    rw [w.fixed]
    exact h s
  | some m =>
    cases m with
    | zero =>
      change _ ≤ 3*q^0
      rw [pow_zero,mul_one]
      exact w.final_slot τ q K (G s) (ok.awards s) (ok.closed i s) d
    | succ m =>
      refine (w.slot τ q K (by linarith) m true _ (lim s) d).trans ?_
      change q*(3*q^m) ≤ 3*q^(m+1)
      rw [pow_succ]
      exact le_of_eq (by ring)

theorem weighted (ok : Rules G) (lim : ∀ s, limited true (G s))
    (pq : 2 ≤ q) (pk : 0 ≤ K) (h : w.funds_takes q K) (m : ℕ) :
    run G i w.actor τ q abs 0 m ≤ w.exposure q K :=
  (run_mono _ _ _ _ (by linarith) le_rfl (w.exposure_pos q K (by linarith) pk) m).trans
    (run_upper _ _ _ _ (by linarith) (w.cost_takes τ q K ok lim pq pk h) m)

def factor := 2+w.d/7
def capitalFactor := 2*(w.factor*(3*w.factor^w.n))/w.d

theorem above : 2 < w.factor := by unfold factor;linarith [w.pos]
theorem enough : 0 < w.capitalFactor := by
  have b : 0 < w.factor := by linarith [w.above]
  have d := w.pos
  unfold capitalFactor
  positivity

theorem lower_gap (lo : initial ≤ w.v) (hi : ∀ s, a s ≤ 3) (s : S) :
    (w.factor/2)*(a s-step G i w.v s) ≤ a s-w.v s-w.d/2 := by
  have u : -4 ≤ w.v s := lo s
  have h := w.slack s
  have e : a s-step G i w.v s ≤ 7 := by linarith [hi s,w.pos]
  unfold factor
  linarith only [h,mul_le_mul_of_nonneg_left e w.pos.le]

theorem paid_for (lo : initial ≤ w.v) (hi : ∀ s, a s ≤ 3) :
    w.funds_takes w.factor w.capitalFactor := by
  intro s
  have k : w.capitalFactor * w.d = 2*(w.factor*(3*w.factor^w.n)) :=
    div_mul_cancel₀ _ w.pos.ne'
  have u := mul_le_mul_of_nonneg_left (w.lower_gap lo hi s) w.enough.le
  linarith only [u,k]

theorem high_moment (ok : Rules G) (lim : ∀ s, limited true (G s))
    (lo : initial ≤ w.v) (hi : ∀ s, a s ≤ 3) (m : ℕ) (s : S) (d : D) :
    run G i w.actor τ w.factor abs 0 m s none d ≤ 7*w.capitalFactor := by
  refine (w.weighted τ _ _ ok lim w.above.le w.enough.le (w.paid_for lo hi) m s none d).trans ?_
  have u : -4 ≤ w.v s := lo s
  change w.capitalFactor*(a s-w.v s) ≤ _
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right (by linarith [hi s]) w.enough.le

#print axioms paid_for
#print axioms high_moment
end
end DoubleSix.Cash.Witness
