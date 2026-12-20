import DoubleSix.Insurance
import DoubleSix.Interest

/-! Geometric and truncated-binomial floors on the standard opening.
The cap on the cube exponent can be any positive number throughout. -/
namespace DoubleSix.Contest
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena
open DoubleSix.Coordinate DoubleSix.Series DoubleSix.Boundary

variable {k n m : ℕ} {t : ℝ}

theorem baseline (hk : 0 < k) (n m : ℕ) :
    0 ≤ F k n m ∧ (1 < m → P k n ≤ F k n m) := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m im =>
    induction n using Nat.strong_induction_on with
    | h n ino =>
      have pos := (sequence hk).positive n
      by_cases a : n=0
      · simp [a,F,P]
      by_cases b : m=0
      · simp [b,F,a]
      by_cases d : m=1
      · subst m
        exact ⟨(mul_nonneg pos.le (by norm_num : (0:ℝ) ≤ 1/2)).trans
          (crawford_ge hk (by omega)),by omega⟩
      have hm : 1 < m := by omega
      suffices h : P k n ≤ F k n m from ⟨pos.le.trans h,fun _ => h⟩
      by_cases e : n=1
      · rw [e,Boundary.first]
        exact (edge hk (by omega)).1
      have hn : 1 < n := by omega
      have cover : Funding k n m (window (P k) n) unit unit 1 := by
        constructor
        · exact zero_lt_one
        · intro i j hi hij _
          rw [identity,window,one_mul]
          exact ((sequence hk).decreases (Nat.sub_le_sub_left hij n)).trans
            ((ino (n-j) (by omega)).2 hm)
        · intro j hj _
          rw [identity,one_mul]
          exact (im (m-j) (by omega) n).1
        · intro f hf _
          rw [identity,window,one_mul]
          exact ((sequence hk).decreases (show n-4*f ≤ n-2*f by omega)).trans
            ((ino (n-4*f) (by omega)).2 hm)
        · intro f hf _
          rw [identity,one_mul]
          exact (im (m-4*f) (by omega) n).1
        · exact fun _ => le_max_right _ _
      have h := cover.opening hk hn hm
      rw [identity,one_mul,← (sequence hk).step (by omega : 0 < n)] at h
      exact h

theorem half_price (hk : 0 < k) (n : ℕ) (hm : 0 < m) :
    P k n * (1/2) ≤ F k n m := by
  by_cases e : n=0
  · norm_num [e,P,F]
  by_cases a : m=1
  · subst m
    exact crawford_ge hk (by omega)
  have q := (baseline hk n m).2 (by omega)
  linarith [(sequence hk).positive n]

noncomputable def normalized (k : ℕ) (t : ℝ) (n m : ℕ) := t^n * F k n m
theorem minimum_le (hk : 0 < k) (ht : Root H t) (n : ℕ) (hm : 0 < m) :
    minimum t ≤ normalized k t n m := by
  have ht0 := positive ht.1
  have h := ((sequence hk).geometric ht n).2
  rw [pow_add] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (half_price hk n hm) (pow_pos ht0 n).le)
  unfold minimum
  rw [div_le_iff₀ (by positivity)]
  linarith

variable {c y : ℝ}

theorem deposit (hk : 0 < k) (ht : Root H t) (hn : 12 ≤ n) (hm : 6 < m)
    (hy : 0 ≤ y) (hc : y ≤ c)
    (win : ∀ j : ℕ, 0 < j → j ≤ 12 → c ≤ normalized k t (n-j) m)
    (loss : ∀ j : ℕ, 0 < j → j ≤ 6 → y ≤ normalized k t n (m-j)) :
    c + tilt t * y ≤ normalized k t n m := by
  have h := positive ht.1
  have p := (slope_bound ht.1 hy hc).1
  let u : Coordinate.Units := ⟨slope t c y,bonus t y,p⟩
  let w : Coordinate.Units := ⟨t^2 * slope t c y,0,mul_nonneg (sq_nonneg t) p⟩
  have a (j : ℕ) (hj : 0 < j) (bj : j ≤ 12) : c * t^j ≤ t^n * F k (n-j) m := by
    have g := mul_le_mul_of_nonneg_right (win j hj bj) (pow_pos h j).le
    unfold normalized at g
    rw [mul_right_comm,← pow_add,Nat.sub_add_cancel (by omega : j ≤ n)] at g
    exact g
  have f : Funding k n m (fun j => t^j) u w (t^n) := by
    constructor
    · exact pow_pos h _
    · intro i j hi hij bj
      exact (incline ht.1 hy hc hi hij).trans (a _ (by omega) (by omega))
    · intro j hj bj
      simpa [u,Coordinate.Units.eval,normalized] using
        ((bonus_bound ht.1 hy).2.trans (loss _ hj bj))
    · intro d hd bd
      simpa [w,Coordinate.Units.eval] using
        ((raised ht.1 hy hc hd).trans (a _ (by omega) (by omega)))
    · intro d _ _
      simpa [w,Coordinate.Units.eval] using
        mul_nonneg (pow_pos h n).le (baseline hk n (m-4*d)).1
    · intro z
      have q := (insurance ht.1 c y z).trans
        (max_le_max (loss 2 (by decide) (by decide)) le_rfl)
      simpa [normalized,u,w,Coordinate.Units.eval] using q
  have q := f.opening hk (by omega) (by omega)
  change slope t c y * Series.price H t + bonus t y ≤ normalized k t n m at q
  rw [ht.2,mul_one] at q
  convert q using 1
  unfold slope tilt bonus
  ring

theorem minorant (hk : 0 < k) (ht : Root H t) :
    Strips.Minorant (normalized k t) 6 12 (tilt t) (minimum t) := by
  have h := positive ht.1
  refine ⟨rate_nonneg ht.1,by decide,by decide,?_,?_,?_⟩
  · unfold minimum
    positivity
  · exact fun i _ hi => minimum_le hk ht i hi
  intro i j hi hj a b
  exact deposit hk ht hi hj

theorem truncated (hk : 0 < k) (ht : Root H t) (n : ℕ) (hm : 0 < m) :
    minimum t * Strips.floorPrice (tilt t) (n/12) ((m-1)/6) ≤ t^n * F k n m :=
  (minorant hk ht).grow n m hm

#print axioms baseline
#print axioms deposit
#print axioms truncated
end DoubleSix.Contest
