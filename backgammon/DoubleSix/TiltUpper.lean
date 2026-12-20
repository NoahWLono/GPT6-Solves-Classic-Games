import DoubleSix.TiltOdds

/-! Resolve the short-score exceptions with an absolute geometric
certificate. This removes the prefactor in the exponential estimate. -/
namespace DoubleSix.Tilt
open DoubleSix.Full DoubleSix.Contest DoubleSix.Stakes

variable {k h n m U V N : ℕ} {p q r : ℝ}

theorem setup (gap : r*V < (U:ℝ)) (N : ℕ) :
    ∃ q p : ℝ, 1 < q ∧ CurveTest U V N q p r := by
  obtain ⟨M,m0,m1,m2⟩ := budget gap N
  exact ⟨(M+1)/M,_,(lt_div_iff₀ m0).mpr (by linarith),
    exponential m0 (div_mul_cancel₀ _ m0.ne') m1 m2⟩

theorem long_edge (hk : 0 < k) (one : 1 < q) (small : q^(V*2) ≤ 32/31)
    (size : 4*(m-1) ≤ n) : F k n m*q^(V*n) ≤ 1 := by
  let a : ℝ := 32/31
  let b : ℝ := 18/19
  have g : F k n m * (a^n * b^(m-1)) ≤ 1 := by
    simpa only [a,b,Nat.cast_ofNat,show (31:ℝ)+1=32 by norm_num,
      show (18:ℝ)+1=19 by norm_num] using
        Digits.rate_31_18.pair.price (standard hk) n m
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (baseline hk n m).1) g
  let i := n-2*(m-1)
  have enough : n ≤ 2*i := by unfold i; omega
  refine le_trans (pow_le_pow_right₀ one.le (Nat.mul_le_mul_left V enough)) ?_
  rw [← Nat.mul_assoc,pow_mul]
  refine le_trans (pow_le_pow_left₀ (pow_nonneg (zero_le_one.trans one.le) _) small i) ?_
  have a0 : 0 ≤ a := by unfold a; norm_num
  have valid : 1 ≤ a^2*b := by unfold a b; norm_num
  have e := le_mul_of_one_le_right (pow_nonneg a0 i)
    (one_le_pow₀ (n:=m-1) valid)
  rwa [mul_pow,←pow_mul,←mul_assoc,←pow_add,show i+2*(m-1)=n by unfold i; omega] at e

theorem short_edge (hk : 0 < k) (one : 1 < q) (b : CurveTest U V N q p r)
    (base : 32 ≤ N) (near : 4*(m-1) ≤ N) (nm : m ≤ n) :
    F k n m*q^(V*n) ≤ 1 := by
  have c := b.up base
  have little : q^(V*2) ≤ 32/31 := by
    have e := (b.win 2 (by decide) (by omega)).2
    norm_num at c e
    linarith only [c,b.small,e]
  by_cases wide : 4*(m-1) ≤ n
  · exact long_edge hk one little wide
  have pos : 0 < m := by omega
  have e : F k n m ≤ 1/2 := by
    linarith only [ahead hk pos nm,flip k pos (pos.trans_le nm)]
  have d : q^(V*n) ≤ 2 := by
    have z : n ≤ N := by omega
    linarith only [(b.win n (by omega) z).2,b.up z,b.small]
  have a := mul_le_mul e d (pow_nonneg (zero_le_one.trans one.le) _) (by norm_num)
  linarith only [a]

theorem all_scores (hk : 0 < k) (one : 1 < q) (b : CurveTest U V N q p r)
    (base : 32 ≤ N) (room : 6*2^h ≤ N) (lo : 1 ≤ r) (gap : r*V < (U:ℝ))
    (test : W h r ≤ 0) (n m : ℕ) :
    F k n m*q^(V*n) ≤ q^(U*(m-1)) := by
  have vu : V ≤ U := by
    exact_mod_cast (le_mul_of_one_le_left (Nat.cast_nonneg V) lo).trans gap.le
  suffices all : ∀ z, Geo k U V q z from all (n+m+1) n m (by omega)
  intro z
  induction z with
  | zero => intro i j h; omega
  | succ z prev =>
    intro i j len
    by_cases before : i < j
    · have e := mul_le_mul_of_nonneg_right ((standard hk).bound i j)
        (pow_nonneg (zero_le_one.trans one.le) (V*i))
      rw [one_mul] at e
      exact e.trans (pow_le_pow_right₀ one.le (Nat.mul_le_mul vu (by omega)))
    by_cases close : j ≤ 2^h
    · exact (short_edge hk one b base (by omega) (by omega : j ≤ i)).trans
        (one_le_pow₀ one.le)
    have large : 0 < 2^h := Nat.pow_pos (by decide)
    have ih : Geo k U V q (i+j) := fun x y xy => prev x y (by omega)
    exact ih.step one (by omega) (by omega) b room (by omega) lo test

theorem match_upper (lo : 1 ≤ r) (gap : r*V < (U:ℝ)) (test : W h r ≤ 0) :
    ∃ q : ℝ, 1 < q ∧ ∀ k : ℕ, 0 < k → ∀ n m,
      F k n m * q^(V*n) ≤ q^(U*(m-1)) := by
  obtain ⟨q,p,one,b⟩ := setup gap (32 + 6*2^h)
  exact ⟨q,one,fun _ hk => all_scores hk one b (by omega) (by omega) lo gap test⟩

#print axioms match_upper
end DoubleSix.Tilt
