import DoubleSix.CashMeasure

/-! Computable rational bounds on high-stake payments for either
optimal controller of the full fifteen-checker program. -/
namespace DoubleSix.Cash.Pivot.Whole
open Code Filter Topology
open DoubleSix.Enumerate (Fifteen)
open DoubleSix.Unlimited
variable (j : Bool) (size : Fifteen) (i : Bool)

def boost (n : ℕ) : ℚ := 2+toll n/7
def cushion (n : ℕ) : ℚ := 7*(2*(boost n*(3*boost n^n))/toll n)
def allowance (n k : ℕ) : ℚ := (2/boost n)^k * cushion n

theorem boost_cast : (boost (index j size i) : ℝ) = (w j size i).factor := by
  simp only [boost,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat]
  rfl

theorem cushion_cast :
    (cushion (index j size i) : ℝ) = 7*(w j size i).capitalFactor := by
  simp only [cushion,Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,boost_cast]
  rfl

theorem moment {D : Type} (τ : Actor Node D) (s : Node) (d : D) (n : ℕ) :
    run (Board.table j) i (bot j size i) τ (boost (index j size i)) abs 0 n s none d ≤
      (cushion (index j size i) : ℝ) := by
  rw [boost_cast,cushion_cast]
  have lo : initial ≤ (w j size i).v := rise (Board.table j) i (Nat.zero_le (index j size i))
  have h := (compute j size i).verified (applies j size i)
  exact (w j size i).high_moment τ (Board.certificate j) (Board.once j) lo
    (fun t => (abs_le.mp (h.inside t)).2) n s d

theorem tail {D : Type} (τ : Actor Node D) (s : Node) (d : D) (k : ℕ) :
    let X := largePaid i (bot j size i) τ (Board.table j) s none d k
    Tendsto (fun n => portion i (bot j size i) τ (Board.table j) n k s none d)
      atTop (𝓝 X) ∧ X ≤ (allowance (index j size i) k : ℝ) := by
  simp only [allowance,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat]
  exact threshold_total _ _ _ _ _ _
    (by rw [boost_cast];exact (w j size i).above.le) s none d (moment j size i τ s d) k

theorem vanishes :
    Tendsto (fun k => (allowance (index j size i) k : ℝ)) atTop (𝓝 0) := by
  have h : (2:ℝ) < boost (index j size i) := by rw [boost_cast];exact (w j size i).above
  have p : (0:ℝ) < boost (index j size i) := by linarith
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (0:ℝ) ≤ 2/boost (index j size i) by positivity) ((div_lt_one p).mpr h)
  simpa only [allowance,Rat.cast_mul,Rat.cast_pow,Rat.cast_div,Rat.cast_ofNat,zero_mul] using
    z.mul_const (cushion (index j size i) : ℝ)

#print axioms moment
#print axioms tail
#print axioms vanishes
end DoubleSix.Cash.Pivot.Whole
