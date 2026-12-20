import DoubleSix.LoneQuadratic

/-! A concrete exact coefficient. The radius is maximal for the
fixed checker rule over all live rows, not necessarily for the
opening equality in isolation. -/
namespace DoubleSix.Lone.Toss
noncomputable section

def coefficient := (4+5*chance)/(2+chance)
def radius := edge 6 13 / (5-coefficient)
def top := 4*capacity + 5*count
def bottom := 2*capacity + count

theorem range : 2 < coefficient ∧ coefficient < 3 := by
  have p : 0 < 2+chance := by linarith only [proper.1]
  rw [coefficient,lt_div_iff₀ p,div_lt_iff₀ p]
  constructor <;> linarith only [proper.1,proper.2]

theorem fraction (n m : ℝ) (pn : 0 < n) (pm : 0 < m) :
    (4+5*(n/m))/(2+n/m) = (4*m+5*n)/(2*m+n) := by
  rw [div_eq_div_iff (by positivity) (by positivity)]
  field_simp

theorem certified : coefficient = (top:ℝ)/bottom := by
  have e : (0:ℝ) < capacity := Nat.cast_pos.mpr (sizes.1.trans sizes.2)
  have p : (0:ℝ) < count := Nat.cast_pos.mpr sizes.1
  rw [coefficient,chance,top,bottom]
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  exact fraction _ _ p e

theorem sizable : 1/10 ≤ radius := by
  have p : 0 < 5-coefficient := by linarith only [range.2]
  rw [radius,le_div_iff₀ p]
  linarith only [range.1,ordered.1]

theorem guard (u : ℝ) :
    Optimal (adjust u coefficient).terms ↔ |u| ≤ radius := by
  have p : 0 < 5-coefficient := by linarith only [range.2]
  rw [Schedule.exact_test,tilt,abs_mul,abs_of_pos p,radius,le_div_iff₀ p]

theorem neutral {u : ℝ} (hu : |u| ≤ radius) :
    opening (adjust u coefficient) = 0 := by
  have e := (Schedule.exact_test _).mp ((guard u).mpr hu)
  have p : 0 < 2+chance := by linarith only [proper.1]
  rw [identity ((tilt _ _).mp e),coefficient,div_mul_cancel₀ _ p.ne',sub_self,mul_zero]

theorem identified {u σ : ℝ} (up : u ≠ 0)
    (ok : Optimal (adjust u σ).terms) (zero : opening (adjust u σ) = 0) :
    σ = coefficient := by
  have e := (tilt u σ).mp ((Schedule.exact_test _).mp ok)
  rw [identity e] at zero
  have p : 0 < 2+chance := by linarith only [proper.1]
  rw [coefficient,eq_div_iff p.ne']
  exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left up)).symm

#print axioms certified
#print axioms guard
#print axioms neutral
#print axioms identified
end
end DoubleSix.Lone.Toss
