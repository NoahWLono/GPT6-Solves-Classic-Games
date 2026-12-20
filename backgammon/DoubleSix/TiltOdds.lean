import DoubleSix.TiltLift
import DoubleSix.StakeMatch

/-! The tilt tests have a fixed finite horizon in points, so it suffices
to linearize two geometric sequences over a finite interval. -/
namespace DoubleSix.Tilt
open DoubleSix.Full DoubleSix.Arena DoubleSix.Contest DoubleSix.Stakes
open DoubleSix.Coordinate DoubleSix.Boundary

variable {k h n m U V N : ℕ} {p q r : ℝ}

def Geo (k U V : ℕ) (q : ℝ) (z : ℕ) : Prop :=
  ∀ i j, i+j < z → F k i j * q^(V*i) ≤ q^(U*(j-1))

noncomputable def affine (p H : ℝ) (u : 0 ≤ p) (v : 0 ≤ H) : Units :=
  ⟨H*p,H,mul_nonneg v u⟩

theorem affine_eval {H : ℝ} (u : 0 ≤ p) (v : 0 ≤ H) (z : ℝ) :
    (affine p H u v).eval z = H*(1+p*z) := by
  unfold affine Units.eval
  ring

abbrev CurveTest (U V N : ℕ) (q p r : ℝ) :=
  Slope N (fun j => q^(V*j)) (fun j => 1/q^(U*j)) p r

section
variable (g : Geo k U V q (n+m)) (one : 1 < q)
    (hn : 1<n) (hm : 1<m)
include g one hn hm

theorem Geo.won (j : ℕ) (pos : 0 < j) :
    q^(V*n) * probability.eval (prizes k n m false j) ≤ q^(U*(m-1))*q^(V*j) := by
  rw [gains k hn hm pos,mul_comm]
  by_cases t : j ≤ n
  · have e := mul_le_mul_of_nonneg_right (g (n-j) m (by omega))
      (pow_nonneg (zero_le_one.trans one.le) (V*j))
    rwa [mul_assoc,← pow_add,← Nat.mul_add,Nat.sub_add_cancel t] at e
  rw [F,if_pos (by omega),one_mul]
  exact (pow_le_pow_right₀ one.le (Nat.mul_le_mul_left V (le_of_not_ge t))).trans
    (le_mul_of_one_le_left (pow_nonneg (zero_le_one.trans one.le) _) (one_le_pow₀ one.le))

theorem Geo.lost (j : ℕ) (pos : 0 < j) :
    q^(V*n) * probability.eval (prizes k n m true j) ≤ q^(U*(m-1))*(1/q^(U*j)) := by
  rw [loses k hn hm pos,mul_comm]
  by_cases t : j < m
  · rw [mul_one_div,le_div_iff₀ (pow_pos (zero_lt_one.trans one) _)]
    refine le_trans (mul_le_mul_of_nonneg_right (g n (m-j) (by omega))
      (pow_nonneg (zero_le_one.trans one.le) _)) ?_
    rw [← pow_add,← Nat.mul_add,show m-j-1+j=m-1 by omega]
  rw [F,if_neg (by omega),if_pos (by omega),zero_mul]
  have qp := zero_lt_one.trans one
  positivity

theorem Geo.step (b : CurveTest U V N q p r) (room : 6*2^h ≤ N)
    (enough : 2^h < m) (lo : 1 ≤ r) (test : W h r ≤ 0) :
    F k n m*q^(V*n) ≤ q^(U*(m-1)) := by
  have qp := zero_lt_one.trans one
  have A := (pow_pos qp (V*n)).le
  have B := (pow_pos qp (U*(m-1))).le
  let u := timesP _ A
  let v := affine _ _ b.pos B
  have prices : Awards k h n m r u v := by
    intro t j pos cap
    unfold u v
    rw [times_eval,affine_eval]
    cases t
    · exact (g.won one hn hm j pos).trans
        (mul_le_mul_of_nonneg_left (b.win j pos (cap.trans room)).2 B)
    exact (g.lost one hn hm j pos).trans (mul_le_mul_of_nonneg_left
      ((b.loss j pos (cap.trans room)).2.trans (by simp only [reward,if_true]; exact le_of_eq (by ring))) B)
  have init : u.eval (-1) ≤ v.eval 0 := by
    unfold u v
    rw [times_eval,affine_eval,chance]
    simpa using B
  have paid := prices.lift hn hm enough lo test init
  unfold u v at paid
  rw [times_eval,affine_eval,price k (by omega : 0 < n) (by omega : 0 < m),mul_zero,
    add_zero,mul_one,mul_comm] at paid
  exact paid

end

#print axioms Geo.step
end DoubleSix.Tilt
