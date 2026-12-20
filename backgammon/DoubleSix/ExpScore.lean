import DoubleSix.ExpLocal

/-! From a one-game test to a uniform geometric upper bound.
A fixed prefactor is first allowed at the boundary. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt DoubleSix.Series
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Boundary

structure Test (A L : ℝ) : Prop where
  gain : 1 < A
  loss : 0 < L
  small : L ≤ 1
  proof : ∃ h, J h A L ≤ 1

variable {h n m : ℕ} {A L C t : ℝ}

theorem Test.below (ok : Test A L) (rt : Root H t) : A < t := by
  obtain ⟨h,cert⟩ := ok.proof
  have x := strict ok.gain ok.loss ok.small cert
  by_contra! above
  have y := law.raise (zero_le_one.trans rt.1) above
  rw [rt.2,mul_one] at y
  exact not_lt_of_ge (above.trans y)
    (mul_lt_of_lt_one_right (zero_lt_one.trans_le rt.1) x)

theorem test_exists (rt : Root H t) (one : 1 < A) (lt : A < t) :
    Test A (1-A/t) := by
  have tp := zero_lt_one.trans_le rt.1
  have p := zero_lt_one.trans one
  have pos : 0 < 1-A/t := sub_pos.mpr ((div_lt_iff₀ tp).mpr (by simpa using lt))
  have up := sub_le_self (1:ℝ) (div_nonneg p.le tp.le)
  refine ⟨one,pos,up,0,?_⟩
  have cost : Series.price H A ≤ A/t := by
    apply (le_div_iff₀ tp).mpr
    rw [mul_comm]
    simpa only [rt.2,mul_one] using law.raise p.le lt.le
  linarith only [cost,smallJ (A:=A) pos.le up]

theorem upper_standard (hn : 1 < n) (hm : 1 < m) (room : 2^h ≤ m) (pos : 0 ≤ C)
    (gain : ∀ j : ℕ, 0 < j → j ≤ depth h → standard (n-j) m ≤ C*A^j)
    (loss : ∀ j : ℕ, 0 < j → j ≤ depth h → standard n (m-j) ≤ C*L^j) :
    standard n m ≤ C * J h A L := by
  have hk := Nat.succ_pos (n+m)
  have room' : n+m+1 ≤ 2^(n+m+1) := Nat.lt_two_pow_self.le
  apply upper hn hm (show m ≤ 2^(n+m+1) by omega) room pos
  · intro j p d
    rw [← sufficient hk (by omega) (by omega)]
    exact gain j p d
  intro j p d
  rw [← sufficient hk (by omega) (by omega)]
  exact loss j p d

theorem lower_standard (big : Big A h) (pl : 0 ≤ L) (up : L ≤ 1)
    (hn : 1 < n) (hm : 1 < m) (room : 2^(h+1) ≤ n) (pos : 0 ≤ C)
    (gain : ∀ j : ℕ, 0 < j → j ≤ depth h → C*A^j ≤ standard (n-j) m)
    (loss : ∀ j : ℕ, 0 < j → j ≤ depth h → C*L^j ≤ standard n (m-j)) :
    C * J h A L ≤ standard n m := by
  have hk := Nat.succ_pos (n+m)
  have room' : n+m+1 ≤ 2^(n+m+1) := Nat.lt_two_pow_self.le
  apply Exponential.lower big pl up hn hm (show n ≤ 2^(n+m+1) by omega) room pos
  · intro j p d
    rw [← sufficient hk (by omega) (by omega)]
    exact gain j p d
  intro j p d
  rw [← sufficient hk (by omega) (by omega)]
  exact loss j p d

def Bound (A L C : ℝ) (n m : ℕ) := standard n m * A^n * L^m ≤ C

theorem advance (one : 1 < A) (pos : 0 < L) (good : J h A L ≤ 1) (budget : 0 ≤ C)
    (hn : 1 < n) (hm : 1 < m) (room : 2^h ≤ m)
    (prev : ∀ i j : ℕ, i+j < n+m → Bound A L C i j) : Bound A L C n m := by
  have pa := zero_lt_one.trans one
  have p : 0 < A^n * L^m := by positivity
  let z := C/(A^n*L^m)
  have zp : 0 ≤ z := div_nonneg budget p.le
  have cmp : standard n m ≤ z * J h A L := by
    apply upper_standard hn hm room zp
    · intro j jp _
      have y := prev (n-j) m (by omega)
      have v := mul_le_mul_of_nonneg_right y (pow_nonneg pa.le j)
      have q : A^n ≤ A^(n-j) * A^j := by
        rw [← pow_add]
        exact pow_le_pow_right₀ one.le (by omega)
      have t := mul_le_mul_of_nonneg_left q
        (mul_nonneg (show 0 ≤ standard (n-j) m from
          (baseline (Nat.succ_pos _) _ _).1) (pow_nonneg pos.le m))
      unfold z
      rw [div_mul_eq_mul_div,le_div_iff₀ p]
      linarith only [v,t]
    intro j jp _
    by_cases endMatch : m ≤ j
    · rw [Nat.sub_eq_zero_of_le endMatch,standard,F,if_neg (by omega),if_pos rfl]
      exact mul_nonneg zp (pow_nonneg pos.le _)
    have v := mul_le_mul_of_nonneg_right (prev n (m-j) (by omega)) (pow_nonneg pos.le j)
    unfold z
    rw [div_mul_eq_mul_div,le_div_iff₀ p,← mul_assoc]
    rwa [mul_assoc,← pow_add,Nat.sub_add_cancel (le_of_not_ge endMatch)] at v
  unfold Bound
  rw [mul_assoc,← le_div_iff₀ p]
  exact cmp.trans (mul_le_of_le_one_right zp good)

#print axioms advance
end DoubleSix.Exponential
