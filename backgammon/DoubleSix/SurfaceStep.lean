import DoubleSix.SurfaceSmooth

/-! A one-sided perturbation leaves the original family. -/
namespace DoubleSix.Surface
noncomputable section
variable {f : Family} {T x y a b ε : ℝ}

theorem Near.margin (p : Near f T ε x y a b) (t : 0 ≤ T) (small : ε ≤ 1)
    (py : 1 ≤ y) (le : y ≤ x) (room : 24*T ≤ y) :
    1/2 < 2*x-y - T*(4*a+2*b+5*ε) := by
  have px := zero_le_one.trans (py.trans le)
  have g := p.good
  unfold bid line at g
  have byx : b*y ≤ x := by
    linarith only [g,mul_nonneg t (add_nonneg (sq_nonneg a) (sq_nonneg b)),
      mul_le_of_le_one_left px p.valid.bound]
  have bt := (mul_le_mul_of_nonneg_left room p.valid.cost).trans byx
  linarith only [py,le,room,bt,mul_le_of_le_one_left t p.valid.bound,
    mul_le_of_le_one_left t small]

theorem Near.outside (p : Near f T ε x y a b) (t : 0 ≤ T) (ep : 0 < ε)
    (small : ε ≤ 1) (py : 1 ≤ y) (le : y ≤ x) (room : 24*T ≤ y) :
    ¬ f.accepts (a+2*ε) (b+ε) := by
  intro ok
  have q := (face ok).worth t (zero_le_one.trans (py.trans le)) (zero_le_one.trans py)
  have r := mul_lt_mul_of_pos_left (p.margin t small py le room) ep
  have g := p.gap
  unfold bid line at *
  linarith only [g,q,r]

theorem step (f : Family) (t : 0 < T) (ep : 0 < ε) (small : ε ≤ 1)
    (py : 1 ≤ y) (le : y ≤ x) (room : 24*T ≤ y) :
    ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ ¬ f.accepts (a+2*ε) (b+ε) ∧
      (∀ j, 1 ≤ j → j ≤ T*ε → smooth f T (x-j) y ≤ smooth f T x y - a*j + ε*j) ∧
      (∀ j, 1 ≤ j → j ≤ T*ε → smooth f T x (y-j) ≤ smooth f T x y + b*j + ε*j) := by
  obtain ⟨a,b,p⟩ := choose f T x y ep
  have y0 := zero_le_one.trans py
  exact ⟨a,b,p.valid.nonneg,p.valid.cost,p.outside t.le ep small py le room,
    fun _ => p.win t (y0.trans le) y0 ep.le, fun _ => p.loss t (y0.trans le) y0 ep.le⟩

#print axioms step
end
end DoubleSix.Surface
