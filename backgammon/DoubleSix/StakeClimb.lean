import DoubleSix.StakeSlope

/-! One reduction in weight every two offers. A given comparison ends
after finitely many raises, independently of the score and of any cube
limit that the real players face. -/
namespace DoubleSix.Stakes

variable {N s n : ℕ} {g l : Curve} {r d e p y z : ℝ}

theorem Slope.climb (h : Slope N g l p r) (rates : Rates r d e)
    (hs : 0 < s) (sn : 6*s*4^n ≤ N) (large : 1 < s ∨ 0 < n)
    (low : d ≤ y) (high : y ≤ 1) (time : y ≤ d+n*e)
    (aim : 1+y-e*(p*s) ≤ z) : Plan g l s 1 y z := by
  have main : 6*s ≤ N := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 4))).trans sn
  induction n generalizing s y z with
  | zero =>
    have fin : 1 < s := large.resolve_right (by omega)
    simp only [Nat.cast_zero,zero_mul,add_zero] at time
    obtain rfl : y=d := le_antisymm time low
    exact Plan.stop fin (h.now rates rates.hi le_rfl le_rfl rates.hi hs main aim)
      rates.lo (h.last rates hs main aim)
  | succ n rec =>
    let t := max d (y-e)
    have dt : d ≤ t := le_max_left _ _
    have ty : t ≤ y := max_le low (sub_le_self _ rates.pos)
    have cost : y-t ≤ e := by linarith only [show y-e ≤ t from le_max_right _ _]
    have credit : t ≤ d+n*e := by
      refine max_le (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) rates.pos)) ?_
      rw [Nat.cast_succ] at time
      linarith only [time]
    have one : t ≤ 1 := ty.trans high
    have nt : 6*(2*(2*s))*4^n ≤ N := by
      rw [pow_succ] at sn
      convert sn using 1
      ring
    have next : 6*(2*(2*s)) ≤ N :=
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0 < 4))).trans nt
    refine Plan.rise (h.now rates rates.hi le_rfl low high hs main aim) ty
      (fun _ => h.dead rates rates.hi le_rfl low high hs main aim) ?_
    have q := h.next hs (by omega) ty cost aim
    have b : t+1-e*(p*↑(2*s:ℕ)) ≤ z-(y-t)*g s := by
      rw [Nat.cast_mul,Nat.cast_ofNat,add_comm t]
      exact q
    refine Plan.rise (h.now rates dt one rates.hi le_rfl (by omega) (by omega) b)
      (le_refl 1) (fun _ => h.dead rates dt one rates.hi le_rfl (by omega) (by omega) b) ?_
    rw [sub_self,zero_mul,sub_zero]
    have fee := mul_nonneg rates.pos (mul_nonneg h.pos (Nat.cast_nonneg s))
    have tgt : 1+t-e*(p*↑(2*(2*s):ℕ)) ≤ z-(y-t)*g s := by
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat]
      linarith only [q,fee]
    exact rec (by omega) nt (Or.inl (by omega)) dt one credit tgt next

theorem Slope.start (h : Slope N g l p r) (rates : Rates r d e) (hn : 0 < n)
    (range : 6*4^n ≤ N) (time : 1 ≤ d+n*e) : Plan g l 1 1 1 2 := by
  have u := mul_nonneg rates.pos h.pos
  apply h.climb rates Nat.one_pos (n:=n) (by simpa only [mul_one] using range)
    (Or.inr hn) rates.hi le_rfl time
  rw [Nat.cast_one,mul_one]
  linarith only [u]

#print axioms Slope.start
end DoubleSix.Stakes
