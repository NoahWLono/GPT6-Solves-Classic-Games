import DoubleSix.UniformBound

/-! Arbitrarily slowly growing stake caps and ordinary tournament
play have the same exponential decay rate on every score ray. -/
namespace DoubleSix.CapRate
open DoubleSix.Surface DoubleSix.Exponential DoubleSix.Contest
open DoubleSix.Boundary DoubleSix.Series Real Filter Topology
noncomputable section
variable {ε x y z : ℝ} {k n m : ℕ → ℕ}

theorem all_caps (ep : 0 < ε) (small : ε ≤ 1) :
    ∃ K, ∀ k n m : ℕ, 0 < k → 0 < m → cost k n m ≤ K + rate k n m + 3*ε*n := by
  obtain ⟨h,big⟩ := enough (one_lt_exp_iff.mpr (show 0 < 2*ε by positivity))
  let T := (depth h:ℝ)/ε
  have d : (0:ℝ) < depth h := by
    have lo := (MatchRate.depth_bound h).1.trans (MatchRate.depth_bound h).2
    exact_mod_cast (show 0 < depth h by omega)
  have pt := div_pos d ep
  have size : (depth h:ℝ) ≤ T*ε := (div_mul_cancel₀ _ ep.ne').ge
  exact ⟨fund T (log 2-log ε),fun _ n _ hk hm => bound hk ep small (precise ep big) pt size le_rfl n hm⟩

theorem tracking (px : 0 ≤ x) (live : ∀ᶠ i in atTop, 0 < m i)
    (active : ∀ᶠ i in atTop, 0 < k i)
    (hx : Tendsto (fun i => n i / (i:ℝ)) atTop (𝓝 x))
    (path : Tendsto (fun i => rate (k i) (n i) (m i) / i) atTop (𝓝 z)) :
    Tendsto (fun i => -log (F (k i) (n i) (m i)) / i) atTop (𝓝 z) := by
  have vanish (C : ℝ) : Tendsto (fun i : ℕ => C/i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  constructor
  · intro w lt
    have lower := path.sub (vanish (log 2))
    rw [sub_zero] at lower
    filter_upwards [lower.eventually (lt_mem_nhds lt),live,active] with i less good hk
    refine lt_of_lt_of_le less ?_
    change rate (k i) (n i) (m i) / i - log 2 / i ≤ cost (k i) (n i) (m i) / i
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [upper_cost hk (n i) good]) (Nat.cast_nonneg _)
  intro w lt
  obtain ⟨ε,p,small,room⟩ := MatchRate.tiny (show 0 ≤ 3*x from mul_nonneg (by norm_num) px) (sub_pos.mpr lt)
  obtain ⟨K,upper_all⟩ := all_caps p small
  have bound : z + 3*ε*x < w := by linarith only [room,p]
  have high := ((vanish K).add path).add (tendsto_const_nhds.mul hx (a:=3*ε))
  rw [zero_add] at high
  filter_upwards [high.eventually (gt_mem_nhds bound),live,active] with i more good hk
  refine lt_of_le_of_lt ?_ more
  change cost (k i) (n i) (m i) / i ≤ K/i + rate (k i) (n i) (m i) / i + 3*ε*(n i / (i:ℝ))
  rw [← mul_div_assoc,← add_div,← add_div]
  exact div_le_div_of_nonneg_right (upper_all _ _ _ hk good) (Nat.cast_nonneg _)

theorem growing_rate (px : 0 ≤ x) (py : 0 ≤ y) (grow : Tendsto k atTop atTop)
    (hx : Tendsto (fun i => n i / (i:ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun i => m i / (i:ℝ)) atTop (𝓝 y)) :
    Tendsto (fun i => rate (k i) (n i) (m i) / i) atTop (𝓝 (MatchRate.rate x y)) := by
  let X := fun i : ℕ => n i / (i:ℝ)
  let Y := fun i : ℕ => m i / (i:ℝ)
  have nx (i : ℕ) : 0 ≤ X i := by unfold X;positivity
  have ny (i : ℕ) : 0 ≤ Y i := by unfold Y;positivity
  have path : Tendsto (fun i => MatchRate.rate (X i) (Y i)) atTop (𝓝 (MatchRate.rate x y)) :=
    continuous_path MatchRate.family px py nx ny hx hy
  obtain ⟨C,_,hC⟩ := uniform
  have big : Tendsto (fun i => (2:ℝ)^(k i)) atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).comp grow
  have small : Tendsto (fun i => (2*C)/(2:ℝ)^(k i)*X i) atTop (𝓝 0) := by
    have r := (tendsto_const_nhds.div_atTop big (a:=2*C)).mul hx
    rw [zero_mul] at r
    exact r
  have left := path.sub small
  have right := path.add small
  rw [sub_zero] at left
  rw [add_zero] at right
  have e : ∀ᶠ i in atTop,
      |rate (k i) (X i) (Y i)-MatchRate.rate (X i) (Y i)| ≤ (2*C)/(2:ℝ)^(k i)*X i := by
    filter_upwards [grow.eventually (eventually_gt_atTop 1)] with i g
    obtain ⟨h,t⟩ := Nat.exists_eq_succ_of_ne_zero (show k i ≠ 0 by omega)
    rw [t,pow_succ,show 2*C/(2^h*2)=C/(2:ℝ)^h by field_simp; ring]
    exact (hC h (by omega) (X i) (Y i) (nx i) (ny i)).1
  simp_rw [normalized]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' left right
    (e.mono (fun i u => by dsimp [X,Y] at u ⊢;linarith only [(abs_le.mp u).1]))
    (e.mono (fun i u => by dsimp [X,Y] at u ⊢;linarith only [(abs_le.mp u).2]))

theorem growing (px : 0 ≤ x) (py : 0 ≤ y) (grow : Tendsto k atTop atTop)
    (live : ∀ᶠ i in atTop, 0 < m i)
    (hx : Tendsto (fun i => n i / (i:ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun i => m i / (i:ℝ)) atTop (𝓝 y)) :
    Tendsto (fun i => -log (F (k i) (n i) (m i)) / i) atTop (𝓝 (MatchRate.rate x y)) :=
  tracking px live (grow.eventually (eventually_gt_atTop 0)) hx (growing_rate px py grow hx hy)

#print axioms all_caps
#print axioms growing
end
end DoubleSix.CapRate
