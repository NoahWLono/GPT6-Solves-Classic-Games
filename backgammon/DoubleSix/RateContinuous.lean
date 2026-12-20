import DoubleSix.RateShape

/-! Continuity from within the nonnegative quadrant, including paths
with opponent distance sublinear in the scaling parameter. The loss
coordinate of a supporting line need not be uniformly bounded. -/
namespace DoubleSix.MatchRate
open DoubleSix.Surface Filter Topology
noncomputable section
variable {x y z w δ : ℝ}

theorem relative (px : 0 ≤ x) (py : 0 ≤ y) (ep : 0 ≤ δ) (small : δ ≤ 1)
    (x' : z ≤ x+δ) (y' : y*(1-δ) ≤ w) :
    rate z w ≤ rate x y + δ*(x+1) := by
  apply maximal
  intro a b ok
  obtain ⟨pa,lim,pb⟩ := family.box ok
  have val : line a b x y ≤ rate x y := (face ok).price x y px py
  have one := sub_nonneg.mpr small
  have cost : 0 ≤ rate x y := nn family px py
  have pp := mul_nonneg ep (add_nonneg px zero_le_one)
  unfold line at *
  linarith only [mul_le_mul_of_nonneg_right val one,
    mul_le_mul_of_nonneg_left x' pa,mul_le_mul_of_nonneg_left y' pb,
    mul_le_of_le_one_left pp lim,mul_nonneg ep cost]

theorem tiny (px : 0 ≤ x) (p : 0 < w) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε*(x+1) < w := by
  have h := add_pos_of_nonneg_of_pos px zero_lt_one
  let d := w/(x+1)
  have pd : 0 < d := div_pos p h
  obtain ⟨ε,a,b⟩ := exists_between (lt_min zero_lt_one pd)
  exact ⟨ε,a,(b.trans_le (min_le_left _ _)).le,(lt_div_iff₀ h).mp (b.trans_le (min_le_right _ _))⟩

theorem continuous_path {X Y : ℕ → ℝ} (px : 0 ≤ x) (py : 0 ≤ y)
    (nx : ∀ i, 0 ≤ X i) (ny : ∀ i, 0 ≤ Y i)
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y)) :
    Tendsto (fun i => rate (X i) (Y i)) atTop (𝓝 (rate x y)) := by
  apply tendsto_order.mpr
  constructor
  · intro z lt
    obtain ⟨_,⟨a,b,ok,rfl⟩,high⟩ :=
      exists_lt_of_lt_csSup ⟨0,contains family x y⟩ lt
    have tend : Tendsto (fun i => line a b (X i) (Y i)) atTop (𝓝 (line a b x y)) :=
      (tendsto_const_nhds.mul hx).sub (tendsto_const_nhds.mul hy)
    filter_upwards [tend.eventually (lt_mem_nhds high)] with i hi
    exact lt_of_lt_of_le hi ((face ok).price _ _ (nx i) (ny i))
  intro z lt
  obtain ⟨δ,p,small,room⟩ := tiny px (sub_pos.mpr lt)
  have left : ∀ᶠ i in atTop, X i ≤ x+δ :=
    (hx.eventually (gt_mem_nhds (lt_add_of_pos_right x p))).mono (fun _ h => le_of_lt h)
  have right : ∀ᶠ i in atTop, y*(1-δ) ≤ Y i := by
    rcases py.eq_or_lt with e|yp
    · subst y
      simpa using (Eventually.of_forall ny : ∀ᶠ i in atTop, 0 ≤ Y i)
    have sep : y*(1-δ) < y := by linarith only [mul_pos yp p]
    exact (hy.eventually (lt_mem_nhds sep)).mono (fun _ h => le_of_lt h)
  filter_upwards [left,right] with i l r
  exact lt_of_le_of_lt (relative px py p.le small l r) (by linarith only [room])

#print axioms continuous_path
end
end DoubleSix.MatchRate
