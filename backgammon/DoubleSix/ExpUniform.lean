import DoubleSix.ExpScore

/-! The small-loss comparison at zero personal limit controls any
fixed boundary strip. Concatenation removes the unknown prefactor. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt DoubleSix.Series
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Boundary

variable {h n m : ℕ} {A L C t : ℝ}

theorem shortSide (one : 1 < A) (pl : 0 < L) (up : L ≤ 1)
    (cover : A ≤ C) (m : ℕ) (small : n ≤ 1) : Bound A L C n m := by
  have pa := zero_lt_one.trans one
  have size : A^n ≤ A := by simpa using pow_le_pow_right₀ one.le small
  have p : standard n m ≤ 1 := full_le (Nat.succ_pos _) _ _
  have q : 0 ≤ standard n m := (baseline (Nat.succ_pos _) _ _).1
  apply le_trans (mul_le_of_le_one_right (mul_nonneg q (pow_nonneg pa.le _))
    (pow_le_one₀ pl.le up))
  exact (mul_le_of_le_one_left (pow_nonneg pa.le _) p).trans (size.trans cover)

theorem withStrip (one : 1 < A) (pl : 0 < L) (up : L ≤ 1)
    (cover : A ≤ C) (good : J h A L ≤ 1)
    (strip : ∀ i j : ℕ, j ≤ 2^h → Bound A L C i j) (n m : ℕ) : Bound A L C n m := by
  suffices d : ∀ z i j : ℕ, i+j < z → Bound A L C i j from d (n+m+1) n m (by omega)
  intro z
  induction z with
  | zero => intro i j le; omega
  | succ z prev =>
    intro i j le
    by_cases small : i ≤ 1
    · exact shortSide one pl up cover _ small
    by_cases base : j ≤ 2^h
    · exact strip i j base
    have p : 0 < (2:ℕ)^h := by positivity
    exact advance one pl good ((zero_le_one.trans one.le).trans cover) (by omega)
      (by omega) (by omega) fun x y len => prev x y (by omega)

theorem firstStrip (rt : Root H t) (one : 1 < A) (lt : A < t) (n m : ℕ) :
    Bound A (1-A/t) A n m := by
  have tp := zero_lt_one.trans_le rt.1
  have p := zero_lt_one.trans one
  have pos : 0 < 1-A/t := sub_pos.mpr ((div_lt_iff₀ tp).mpr (by simpa using lt))
  have up := sub_le_self (1:ℝ) (div_nonneg p.le tp.le)
  have cert : J 0 A (1-A/t) ≤ 1 := by
    have cost : Series.price H A ≤ A/t := by
      apply (le_div_iff₀ tp).mpr
      rw [mul_comm]
      simpa only [rt.2,mul_one] using law.raise p.le lt.le
    linarith only [cost,smallJ (A:=A) pos.le up]
  refine withStrip one pos up le_rfl cert ?_ n m
  intro i j hj
  by_cases x : i=0
  · exact shortSide one pos up le_rfl _ (by omega)
  have ip := Nat.pos_of_ne_zero x
  by_cases z : j=0
  · subst j
    simp [Bound,standard,F,x,p.le]
  obtain rfl : j=1 := by norm_num at hj; omega
  have k := Nat.succ_pos (i+1)
  have cost := ((sequence k).geometric rt i).1
  have low := (sequence k).positive i
  have cap := (mul_le_mul_of_nonneg_left (crawford_le k ip) (pow_nonneg p.le i)).trans
    ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le lt.le i) low.le).trans cost)
  unfold Bound standard
  rw [mul_comm (F _ _ _),pow_one]
  exact (mul_le_mul_of_nonneg_right cap pos.le).trans
    (by rw [one_mul]; exact up.trans one.le)

theorem Test.prefactor (ok : Test A L) :
    ∃ C : ℝ, ∀ n m : ℕ, Bound A L C n m := by
  obtain ⟨t,rt⟩ := law.exists_root.exists
  have lt := ok.below rt
  obtain ⟨h,cert⟩ := ok.proof
  let D := 1-A/t
  have valid := test_exists rt ok.gain lt
  have pos : 0 < D^(2^h:ℕ) := pow_pos valid.loss _
  have cap : A ≤ A / D^(2^h:ℕ) :=
    (le_div_iff₀ pos).mpr (mul_le_of_le_one_right (zero_le_one.trans ok.gain.le)
      (pow_le_one₀ valid.loss.le valid.small))
  refine ⟨_,withStrip ok.gain ok.loss ok.small cap cert ?_⟩
  intro i j small
  have first := firstStrip rt ok.gain lt i j
  have f : 0 ≤ standard i j := (baseline (Nat.succ_pos _) _ _).1
  have m := mul_nonneg f (pow_nonneg (zero_le_one.trans ok.gain.le) i)
  have w : L^j*D^(2^h:ℕ) ≤ D^j :=
    (mul_le_of_le_one_left pos.le (pow_le_one₀ ok.loss.le ok.small)).trans
      (pow_le_pow_of_le_one valid.loss.le valid.small small)
  unfold Bound
  rw [le_div_iff₀ pos,mul_assoc (standard i j*A^i)]
  exact (mul_le_mul_of_nonneg_left w m).trans first

#print axioms Test.prefactor
end DoubleSix.Exponential
