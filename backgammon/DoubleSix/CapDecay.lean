import DoubleSix.CapBarrier

/-! The fixed-cap rate is the support of the one-game price family.
Allow arbitrary sequences approaching either axis. -/
namespace DoubleSix.CapRate
open DoubleSix.Surface DoubleSix.Contest Real Filter Topology

section
variable (f : Family) {x y z w δ : ℝ}
theorem relative (px : 0 ≤ x) (py : 0 ≤ y) (ep : 0 ≤ δ) (small : δ ≤ 1)
    (x' : z ≤ x+δ) (y' : y*(1-δ) ≤ w) :
    support f z w ≤ support f x y + δ*(x+1) := by
  apply maximal
  intro a b ok
  obtain ⟨pa,lim,pb⟩ := f.box ok
  have val : line a b x y ≤ support f x y := (face ok).price x y px py
  have one := sub_nonneg.mpr small
  have cost : 0 ≤ support f x y := nn f px py
  have pp := mul_nonneg ep (add_nonneg px zero_le_one)
  unfold line at *
  linarith only [mul_le_mul_of_nonneg_right val one,
    mul_le_mul_of_nonneg_left x' pa,mul_le_mul_of_nonneg_left y' pb,
    mul_le_of_le_one_left pp lim,mul_nonneg ep cost]

theorem continuous_path {X Y : ℕ → ℝ} (px : 0 ≤ x) (py : 0 ≤ y)
    (nx : ∀ i, 0 ≤ X i) (ny : ∀ i, 0 ≤ Y i)
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun i => support f (X i) (Y i)) atTop (𝓝 (support f x y)) := by
  apply tendsto_order.mpr
  constructor
  · intro z lt
    obtain ⟨_,⟨a,b,ok,rfl⟩,high⟩ :=
      exists_lt_of_lt_csSup ⟨0,contains f x y⟩ lt
    have tend : Tendsto (fun i => line a b (X i) (Y i)) atTop (𝓝 (line a b x y)) :=
      (tendsto_const_nhds.mul hx).sub (tendsto_const_nhds.mul hy)
    filter_upwards [tend.eventually (lt_mem_nhds high)] with i hi
    exact lt_of_lt_of_le hi ((face ok).price _ _ (nx i) (ny i))
  intro z lt
  obtain ⟨δ,p,small,room⟩ := MatchRate.tiny px (sub_pos.mpr lt)
  have left : ∀ᶠ i in atTop, X i ≤ x+δ :=
    (hx.eventually (gt_mem_nhds (lt_add_of_pos_right x p))).mono (fun _ h => le_of_lt h)
  have right : ∀ᶠ i in atTop, y*(1-δ) ≤ Y i := by
    rcases py.eq_or_lt with e|yp
    · subst y
      simpa using (Eventually.of_forall ny : ∀ᶠ i in atTop, 0 ≤ Y i)
    have sep : y*(1-δ) < y := by linarith only [mul_pos yp p]
    exact (hy.eventually (lt_mem_nhds sep)).mono (fun _ h => le_of_lt h)
  filter_upwards [left,right] with i l r
  exact lt_of_le_of_lt (relative f px py p.le small l r) (by linarith only [room])

end

variable {k : ℕ} {x y : ℝ} {n m : ℕ → ℕ}

theorem normalized (k n m i : ℕ) :
    rate k n m / i = rate k (n/(i:ℝ)) (m/(i:ℝ)) := by
  simpa only [div_eq_mul_inv] using (homogeneous (family k) (Nat.cast_nonneg n) (Nat.cast_nonneg m)
    (inv_nonneg.mpr (Nat.cast_nonneg i))).symm

theorem limit_of_edge (e : Edge k)
    (ceiling : ∀ i j : ℕ, 0 < j → rate k i j ≤ log 2 + cost k i j) (px : 0 ≤ x) (py : 0 ≤ y) (live : ∀ᶠ i in atTop, 0 < m i)
    (hx : Tendsto (fun i => n i / (i:ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun i => m i / (i:ℝ)) atTop (𝓝 y)) :
    Tendsto (fun i => -log (F k (n i) (m i)) / i) atTop (𝓝 (rate k x y)) := by
  have path : Tendsto (fun i => rate k (n i) (m i) / i) atTop (𝓝 (rate k x y)) := by
    simp_rw [normalized]
    exact continuous_path (family k) px py (by intro; positivity) (by intro; positivity) hx hy
  have vanish (C : ℝ) : Tendsto (fun i : ℕ => C/i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply tendsto_order.mpr
  constructor
  · intro z lt
    have lower := path.sub (vanish (log 2))
    rw [sub_zero] at lower
    filter_upwards [lower.eventually (lt_mem_nhds lt),live] with i less good
    refine lt_of_lt_of_le less ?_
    change rate k (n i) (m i) / i - log 2 / i ≤ cost k (n i) (m i) / i
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (by linarith only [ceiling (n i) _ good]) (Nat.cast_nonneg _)
  intro z lt
  obtain ⟨ε,p,small,room⟩ := MatchRate.tiny (show 0 ≤ 3*x from mul_nonneg (by norm_num) px) (sub_pos.mpr lt)
  obtain ⟨K,_,upper_all⟩ := finite_error e p small
  have bound : rate k x y + 3*ε*x < z := by linarith only [room,p]
  have high := ((vanish K).add path).add (tendsto_const_nhds.mul hx (a:=3*ε))
  rw [zero_add] at high
  filter_upwards [high.eventually (gt_mem_nhds bound),live] with i more good
  refine lt_of_le_of_lt ?_ more
  change cost k (n i) (m i) / i ≤ K/i + rate k (n i) (m i) / i + 3*ε*(n i / (i:ℝ))
  rw [← mul_div_assoc,← add_div,← add_div]
  exact div_le_div_of_nonneg_right (upper_all _ _ good) (Nat.cast_nonneg _)

theorem decay (hk : 0 < k) (px : 0 ≤ x) (py : 0 ≤ y) (live : ∀ᶠ i in atTop, 0 < m i)
    (hx : Tendsto (fun i => n i / (i:ℝ)) atTop (𝓝 x))
    (hy : Tendsto (fun i => m i / (i:ℝ)) atTop (𝓝 y)) :
    Tendsto (fun i => -log (F k (n i) (m i)) / i) atTop (𝓝 (rate k x y)) :=
  limit_of_edge (edges hk) (fun i _ h => upper_cost hk i h) px py live hx hy

#print axioms decay
end DoubleSix.CapRate
