import DoubleSix.StakeSplit

/-! A strict discriminant bound permits many small coefficient changes.
The first test at equal weights uses zero extra budget. -/
namespace DoubleSix.Stakes.Split
noncomputable section
variable {N s : ℕ} {g l : Curve} {p r d a y u v e : ℝ}

def disc (x : ℝ) := 176*x - 40*x^2 - 145
def floorCost (r d : ℝ) := 3*(1-r*d)
def carry (d y : ℝ) := (2*d-1)/(2-y)

structure StepSize (r e : ℝ) : Prop where
  low : 1 ≤ r
  high : r ≤ 11/10
  step : 0 < e
  room : 4*(13*r+2)*(6*r*e) ≤ disc r

theorem carry_id (hy : y ≤ 1) : carry d y*(2-y) = 2*d-1 := by
  exact div_mul_cancel₀ _ (by linarith : 2-y ≠ 0)

theorem coefficients (ld : 4/5 ≤ d) (hd : d ≤ 1) (hy : y ≤ 1) :
    0 ≤ carry d y ∧ 0 ≤ 1-carry d y*y ∧ d-carry d y = (1-carry d y*y)*(1/2) := by
  have pos : 0 < 2-y := by linarith
  have hi : carry d y ≤ 1 := (div_le_iff₀ pos).mpr (by linarith)
  have lo : 0 ≤ carry d y := div_nonneg (by linarith) pos.le
  refine ⟨lo,sub_nonneg.mpr ((mul_le_of_le_one_right lo hy).trans hi),?_⟩
  linarith only [carry_id (d:=d) hy]

theorem quadratic (h : StepSize r e) (d : ℝ) :
    6*r*e ≤ (13*r+2)*d^2-(12*r+15)*d+(2*r+10) := by
  apply le_of_mul_le_mul_left _ (show 0 < 4*(13*r+2) by linarith only [h.low])
  have room := h.room
  unfold disc at room
  linarith only [room,sq_nonneg (2*(13*r+2)*d-(12*r+15))]

theorem fee_cleared (h : StepSize r e) (t : Valid r d (floorCost r d))
    (lt : y ≤ d) (diff : d-y ≤ e) :
    2*(2*d-1)*floorCost r y ≤
      (2-y)*floorCost r d + (r-1)*(2-2*d*y) := by
  have rp := zero_le_one.trans h.low
  have de := sub_nonneg.mpr lt
  have dp : 0 ≤ d := by linarith only [t.lo]
  have slack := mul_nonneg de t.pos
  have extra := mul_nonneg (mul_nonneg (sub_nonneg.mpr h.low) dp) de
  have cap := mul_le_mul_of_nonneg_left diff rp
  have inc := mul_nonneg (mul_nonneg rp de) (sub_nonneg.mpr t.hi)
  unfold floorCost at slack ⊢
  linarith only [quadratic h d,slack,extra,cap,inc]

theorem fee (h : StepSize r e) (t : Valid r d (floorCost r d))
    (lt : y ≤ d) (diff : d-y ≤ e) :
    2*carry d y*floorCost r y ≤ floorCost r d+(r-1)*(1-carry d y*y) := by
  have hy := lt.trans t.hi
  apply le_of_mul_le_mul_right _ (show 0 < 2-y by linarith)
  have clear := carry_id (d:=d) hy
  have x := congrArg (fun a => 2*a*floorCost r y) clear
  have b := congrArg (fun a => (r-1)*a*y) clear
  dsimp only at x b
  linarith only [fee_cleared h t lt diff,x,b]

theorem scaleDown (h : Slope N g l p r)
    (live : 1 < s) (sn : 6*s ≤ N) (t : Valid r d u) (lt : y ≤ d)
    (pay : 2*carry d y*v ≤ u+(r-1)*(1-carry d y*y))
    (next : Plan g l (2*s) 1 y (cost p (2*s) y v)) :
    Plan g l s 1 d (cost p s d u) := by
  obtain ⟨a,b,c⟩ := coefficients t.lo t.hi (lt.trans t.hi)
  exact combine h (by omega) sn live t a b c pay next

#print axioms fee
end
end DoubleSix.Stakes.Split
