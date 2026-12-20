import DoubleSix.StakeAdvance

/-! Obstruction to every finite plan of the specified form. The two
linear prices are a dual witness independent of the number of rows. -/
namespace DoubleSix.Stakes.Split
noncomputable section

def alpha (r : ℝ) := (13-10*r)/3
def beta (r : ℝ) := (7-4*r)/6
def face (r x y : ℝ) := alpha r*y - beta r*x

structure Low (r : ℝ) : Prop where
  bot : 1 ≤ r
  top : r ≤ 11/10
  gap : disc r ≤ 0

variable {r x y a t : ℝ}
theorem Low.prices (h : Low r) :
    0 ≤ beta r ∧ beta r < alpha r ∧ alpha r ≤ 1 := by
  unfold alpha beta
  constructor
  · linarith only [h.top]
  exact ⟨by linarith only [h.top],by linarith only [h.bot]⟩

theorem Low.half (h : Low r) (pos : 0 ≤ a)
    (left : (x-2*r*y)*a ≤ t) (right : (2*y-r*x)*a ≤ t) :
    face r x y*a ≤ t := by
  obtain ⟨b,_,c⟩ := h.prices
  rcases le_total (2*y) x with le|le
  · have plus := mul_nonneg (mul_nonneg (add_nonneg zero_le_one b)
      (sub_nonneg.mpr le)) pos
    unfold face beta alpha at *
    linarith only [left,plus]
  have plus := mul_nonneg (mul_nonneg
    (show 0 ≤ 2-alpha r by linarith only [c]) (sub_nonneg.mpr le)) pos
  unfold face beta alpha at *
  linarith only [right,plus]

theorem Low.flip (h : Low r) (pos : 0 ≤ a) (py : 0 ≤ y)
    (left : 6*(x-r*y)*a ≤ t) (right : 2*face r x y*a ≤ t) :
    face r y x*a ≤ t := by
  obtain ⟨b,c,d⟩ := h.prices
  apply le_of_mul_le_mul_left _ (show 0 < 6+2*beta r by linarith only [b])
  have m := mul_le_mul_of_nonneg_left left
    (show 0 ≤ alpha r+2*beta r by linarith only [b,c])
  have n := mul_le_mul_of_nonneg_left right
    (show 0 ≤ 6-alpha r by linarith only [d])
  have bonus := mul_nonneg (neg_nonneg.mpr h.gap) (mul_nonneg py pos)
  unfold face beta alpha disc at *
  linarith only [m,n,bonus]

theorem Low.pass (h : Low r) (a : ℝ) (pos : 0 ≤ a) (pay : x ≤ y) :
    alpha r*(y-x)*a ≤ (y-x)*a :=
  mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (sub_nonneg.mpr pay) h.prices.2.2) pos

#print axioms Low.flip
end
end DoubleSix.Stakes.Split
