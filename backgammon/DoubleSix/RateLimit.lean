import DoubleSix.RateContinuous
import DoubleSix.RateLower

/-! Large-deviation formula for standard tournament matches, including
both axes and the critical ray, along arbitrary sequences of scores. -/
namespace DoubleSix.MatchRate
open DoubleSix.Surface DoubleSix.Contest Real Filter Topology

variable {x y : ℝ} {n m : ℕ → ℕ}

theorem normalized (n m i : ℕ) :
    rate n m / i = rate (n/(i:ℝ)) (m/(i:ℝ)) := by
  simpa only [div_eq_mul_inv] using (scale (Nat.cast_nonneg n) (Nat.cast_nonneg m)
    (inv_nonneg.mpr (Nat.cast_nonneg i))).symm

theorem decay (px : 0 ≤ x) (py : 0 ≤ y) (live : ∀ᶠ i in atTop, 0 < m i)
    (hx : Tendsto (fun i => n i / (i:ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun i => m i / (i:ℝ)) atTop (𝓝 y)) :
    Tendsto (fun i => -log (standard (n i) (m i)) / i) atTop (𝓝 (rate x y)) := by
  have path : Tendsto (fun i => rate (n i) (m i) / i) atTop (𝓝 (rate x y)) := by
    simp_rw [normalized]
    exact continuous_path px py (by intro; positivity) (by intro; positivity) hx hy
  have vanish (C : ℝ) : Tendsto (fun i : ℕ => C/i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  constructor
  · intro z lt
    have lower := path.sub (vanish (log 2))
    rw [sub_zero] at lower
    filter_upwards [lower.eventually (lt_mem_nhds lt),live] with i less good
    refine lt_of_lt_of_le less ?_
    change rate (n i) (m i) / i - log 2 / i ≤ cost (n i) (m i) / i
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [upper_cost (n i) good]) (Nat.cast_nonneg _)
  intro z lt
  obtain ⟨ε,p,small,room⟩ := tiny (show 0 ≤ 3*x from mul_nonneg (by norm_num) px) (sub_pos.mpr lt)
  obtain ⟨K,_,upper_all⟩ := finite_error p small
  have bound : rate x y + 3*ε*x < z := by linarith only [room,p]
  have high := ((vanish K).add path).add (tendsto_const_nhds.mul hx (a:=3*ε))
  rw [zero_add] at high
  filter_upwards [high.eventually (gt_mem_nhds bound),live] with i more good
  refine lt_of_le_of_lt ?_ more
  change cost (n i) (m i) / i ≤ K/i + rate (n i) (m i) / i + 3*ε*(n i / (i:ℝ))
  rw [← mul_div_assoc,← add_div,← add_div]
  exact div_le_div_of_nonneg_right (upper_all _ _ good) (Nat.cast_nonneg _)

theorem ratio (px : 0 ≤ x) (hx : Tendsto (fun i => n i / (i:ℝ)) atTop (𝓝 x)) :
    Tendsto (fun i => -log (standard (n i) i) / i) atTop (𝓝 (rate x 1)) := by
  have ip : ∀ᶠ i : ℕ in atTop, 0 < i := eventually_gt_atTop 0
  apply decay (m:=fun i => i) px zero_le_one ip hx
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ip] with i hi
  exact (div_self (Nat.cast_pos.mpr hi : (0:ℝ) < i).ne').symm

#print axioms decay
#print axioms ratio
end DoubleSix.MatchRate
