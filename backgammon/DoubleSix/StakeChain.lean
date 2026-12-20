import DoubleSix.StakeGap

/-! Finite sequence from matched unit weights to the last row. -/
namespace DoubleSix.Stakes.Split
variable {N s i : ℕ} {g l : Curve} {p r d e : ℝ}

theorem chain (h : Slope N g l p r) (a : StepSize r e) (live : 1 < s)
    (cap : 6*s*2^i ≤ N) (t : Valid r d (floorCost r d)) (length : d ≤ 4/5+i*e) :
    Plan g l s 1 d (cost p s d (floorCost r d)) := by
  induction i generalizing s d with
  | zero =>
    rw [pow_zero,mul_one] at cap
    simp only [Nat.cast_zero,zero_mul,add_zero] at length
    rw [le_antisymm length t.lo]
    exact finish h (by omega) cap a.low a.high live
  | succ i ih =>
    rw [Nat.cast_succ] at length
    rw [pow_succ,mul_comm (2^i),← mul_assoc] at cap
    have small : 6*s ≤ N :=
      (Nat.le_mul_of_pos_right (6*s) (by decide : 0<2)).trans
        ((Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<2))).trans cap)
    let y := max (4/5) (d-e)
    have low : 4/5 ≤ y := le_max_left _ _
    have hi : y ≤ d := max_le t.lo (sub_le_self d a.step.le)
    have diff : d-y ≤ e := sub_le_comm.mp (le_max_right (4/5) (d-e))
    have time : y ≤ 4/5+i*e := max_le
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) a.step.le))
      (by linarith only [length])
    have valid : Valid r y (floorCost r y) := by
      have fall := mul_le_mul_of_nonneg_left hi (zero_le_one.trans a.low)
      have pos := t.pos
      unfold floorCost at *
      exact ⟨a.low,low,hi.trans t.hi,by linarith only [pos,fall],le_rfl⟩
    refine scaleDown h live small t hi (fee a t hi diff) (ih (by omega) ?_ valid time)
    rw [show 6*(2*s)=6*s*2 by omega]
    exact cap

theorem start (h : Slope N g l p r) (a : StepSize r e) (cap : 24*2^i ≤ N)
    (time : 1 ≤ 4/5+i*e) : Plan g l 1 1 1 2 := by
  have large : 24 ≤ N :=
    (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<2))).trans cap
  have equal : Valid r 1 0 := ⟨a.low,by norm_num,le_rfl,le_rfl,by linarith only [a.low]⟩
  have pos : 0 < r := zero_lt_one.trans_le a.low
  let d := 1/r
  have hit : r*d = 1 := mul_div_cancel₀ _ pos.ne'
  have low : 4/5 ≤ d := (le_div_iff₀ pos).mpr (by linarith only [a.high])
  have hi : d ≤ 1 := (div_le_iff₀ pos).mpr (by simpa using a.low)
  have zero : floorCost r d = 0 := by rw [floorCost,hit]; ring
  have valid : Valid r d (floorCost r d) :=
    ⟨a.low,low,hi,zero.ge,le_rfl⟩
  have core := chain (s:=4) h a (by decide) cap valid (hi.trans time)
  rw [zero] at core
  have b : 2*carry 1 d*0 ≤ (0:ℝ)+(r-1)*(1-carry 1 d*d) := by
    rw [mul_zero,zero_add]
    exact mul_nonneg (sub_nonneg.mpr a.low)
      (coefficients (by norm_num : (4:ℝ)/5 ≤ 1) le_rfl hi).2.1
  have next := scaleDown (s:=2) h (by decide) (by omega) equal hi b core
  have root := compare (s:=1) h Nat.one_pos (by omega) equal
  norm_num [cost] at root next
  refine Plan.rise root (t:=1) le_rfl (by omega) ?_
  simpa using next

#print axioms start
end DoubleSix.Stakes.Split
