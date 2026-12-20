import DoubleSix.HeatEdge
import Mathlib.Topology.Order.IntermediateValue

/-! Clear the real D-th roots. A rational test parameter now gives
an integer inequality on F^D, useful for rigorous finite-score bounds. -/
namespace DoubleSix.Heat
open DoubleSix.Contest Set
noncomputable section

variable {n m k : ℕ} {w r : ℝ}

def buffer (k : ℕ) := margin k * D k

theorem tilt_bound (nw : 0 ≤ w) (mw : w ≤ 1) (qw : 1+w ≤ (Q k)^(D k))
    (hn : 0 < n) (hm : 0 < m) (large : buffer k ≤ n) :
    F k n m ^ (D k) * ((1+w)^(n-buffer k)*(1-w)^m) ≤ 1 := by
  have one : (1:ℝ) ≤ Q k := by unfold Q; split <;> norm_num
  have d := lt_trans Nat.zero_lt_one (size k)
  have c : Continuous (fun z : ℝ => z^(D k)) := continuous_id.pow _
  obtain ⟨a,⟨pa,aq⟩,e⟩ := intermediate_value_Icc one c.continuousOn
    (show 1+w ∈ Icc ((1:ℝ)^(D k)) (Q k ^ D k) from ⟨by simp [nw],qw⟩)
  obtain ⟨b,⟨pb,bo⟩,f⟩ := intermediate_value_Icc zero_le_one c.continuousOn
    (show 1-w ∈ Icc ((0:ℝ)^(D k)) ((1:ℝ)^(D k)) from
      ⟨by rw [zero_pow d.ne']; linarith,by rw [one_pow]; linarith⟩)
  change a^(D k) = 1+w at e
  change b^(D k) = 1-w at f
  have s := capped pa aq pb bo (by linarith only [e,f]) hn hm
  have u : F k n m * (a^(n-buffer k)*b^m) ≤ 1 := by
    apply le_of_mul_le_mul_right _ (pow_pos (zero_lt_one.trans_le pa) (buffer k))
    rw [one_mul,mul_assoc,mul_right_comm (a^(n-buffer k)),← pow_add,Nat.sub_add_cancel large]
    exact s
  have low : 0 ≤ F k n m * (a^(n-buffer k)*b^m) :=
    mul_nonneg (interval k hn hm).1
      (mul_nonneg (pow_nonneg (zero_le_one.trans pa) _) (pow_nonneg pb _))
  have v := pow_le_one₀ low u (n:=D k)
  rw [mul_pow,mul_pow,← pow_mul,← pow_mul,Nat.mul_comm (n-buffer k),Nat.mul_comm m,
    pow_mul,pow_mul,e,f] at v
  exact v

theorem rational_test (p q : ℕ) (qp : p ≤ q) (pos : 0 < q)
    (limit : (q:ℝ)+p ≤ (Q k)^(D k)*q)
    (hn : 0 < n) (hm : 0 < m) (large : buffer k ≤ n)
    (bound : 0 ≤ r)
    (test : (q:ℝ)^(n-buffer k+m) ≤
      r^(D k) * (((q:ℝ)+p)^(n-buffer k)*((q:ℝ)-p)^m)) :
    F k n m ≤ r := by
  have q0 : (0:ℝ) < q := by exact_mod_cast pos
  have pp : (p:ℝ) ≤ q := by exact_mod_cast qp
  have a : 1+(p:ℝ)/q = (q+p)/q := by field_simp
  have b : 1-(p:ℝ)/q = (q-p)/q := by field_simp
  have o := tilt_bound (w:=(p:ℝ)/q) (by positivity) ((div_le_one q0).mpr pp)
    (k:=k) (by rw [a]; exact (div_le_iff₀ q0).mpr limit) hn hm large
  rw [a,b,div_pow,div_pow,div_mul_div_comm,← pow_add,← mul_div_assoc,
    div_le_iff₀ (by positivity),one_mul] at o
  have nonneg : 0 ≤ ((q:ℝ)+p)^(n-buffer k)*((q:ℝ)-p)^m :=
    mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr pp) _)
  have strict : 0 < ((q:ℝ)+p)^(n-buffer k)*((q:ℝ)-p)^m := by
    by_contra! ne
    rw [le_antisymm ne nonneg,mul_zero] at test
    exact not_le_of_gt (by positivity) test
  exact le_of_not_gt fun gt => not_le_of_gt
    (mul_lt_mul_of_pos_right (pow_lt_pow_left₀ gt bound (ne_of_gt (lt_trans Nat.zero_lt_one (size k))))
      strict) (o.trans test)

#print axioms tilt_bound
#print axioms rational_test
end
end DoubleSix.Heat
