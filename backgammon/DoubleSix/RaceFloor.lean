import DoubleSix.RaceCeiling
import DoubleSix.ScoreFloor
import DoubleSix.Cushion

/-! A point-by-point lower bound for every fresh standard match. The
recurrence for its truncated series charges for six opposing points,
but advances by one point for the trailer. -/
namespace DoubleSix.Contest
open DoubleSix.Series DoubleSix.Boundary DoubleSix.Pascal

variable {k n m b : ℕ} {t : ℝ}

theorem min_pos (ht : 1 ≤ t) : 0 ≤ minimum t := by
  have := positive ht
  unfold minimum
  positivity

theorem short (hk : 0 < k) (ht : Root H t) (hn : n ≤ 2) (hm : 1 < m) (b : ℕ) :
    target t (minimum t) n b ≤ normalized k t n m := by
  have h := positive ht.1
  have h6 := (law.range ht).1
  have e := (post_halves hk n).trans ((baseline hk n m).2 hm)
  refine le_trans (mul_le_mul_of_nonneg_left (first_two ht.1 hn b) (min_pos ht.1)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left e (pow_pos h n).le)
  unfold minimum
  rw [one_div,inv_mul_le_iff₀ (by positivity)]
  rcases (show n=0 ∨ n=1 ∨ n=2 by omega) with rfl|rfl|rfl
  · norm_num
    nlinarith [one_le_pow₀ ht.1 (n:=4),mul_le_mul_of_nonneg_right
      (one_le_pow₀ ht.1 (n:=4)) h.le]
  · norm_num
    linarith only [mul_le_mul_of_nonneg_right (one_le_pow₀ ht.1 (n:=5)) h.le]
  · norm_num
    linarith only [mul_le_mul_of_nonneg_right h6 h.le]

/-- A common expression usable for all board factors and pass rewards.
The score saturates at zero if an award would overshoot the target. -/
theorem pay_goal (ht : Root H t) (hn : 3 ≤ n)
    (previous : ∀ z, z < n → target t (minimum t) z (b+1) ≤ normalized k t z m)
    (j : ℕ) (hj : 0 < j) (z : ℝ)
    (step : z ≤ target t (minimum t) (n-j) (b+1) * t^j)
    (cap : z ≤ target t (minimum t) n (b+1) * t^8) :
    z ≤ t^n * F k (n-j) m := by
  by_cases a : j ≤ n
  · have q := mul_le_mul_of_nonneg_right (previous (n-j) (by omega))
      (pow_pos (positive ht.1) j).le
    unfold normalized at q
    rw [mul_right_comm,← pow_add,Nat.sub_add_cancel a] at q
    exact step.trans q
  rw [F,if_pos (by omega : n-j=0),mul_one]
  exact cap.trans (Pascal.ceiling ht.1 hn _)

theorem lower_step (hk : 0 < k) (ht : Root H t) (hn : 3 ≤ n) (hm : 6 < m)
    (previous : ∀ z, z < n → target t (minimum t) z (b+1) ≤ normalized k t z m)
    (lost : ∀ j, 0 < j → j ≤ 6 →
      target t (minimum t) n b ≤ normalized k t n (m-j)) :
    target t (minimum t) n (b+1) ≤ normalized k t n m := by
  have h := positive ht.1
  have hl := min_pos ht.1
  let y := target t (minimum t) n b
  let x := target t (minimum t) n (b+1)
  let s := balance t (minimum t) n b
  let e := bonus t y
  have eq : s+e=x := sub_add_cancel _ _
  have hs : 0 ≤ s := balance_pos ht.1 hl _ _
  have hy : 0 ≤ y := target_pos ht.1 hl _ _
  have he : 0 ≤ e := (bonus_bound ht.1 hy).1
  let u : Coordinate.Units := ⟨s,e,hs⟩
  let w : Coordinate.Units := ⟨t^2*s,0,mul_nonneg (sq_nonneg t) hs⟩
  have f : Funding k n m (fun j => t^j) u w (t^n) := by
    constructor
    · exact pow_pos h n
    · intro i j hi hij hj
      apply pay_goal ht hn previous j (by omega) _
        (plain_award ht.1 hl n b hi hij hj)
      change s*t^i+e ≤ x*t^8
      rw [← eq,add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ht.1 (by omega)) hs)
        (le_mul_of_one_le_right he (one_le_pow₀ ht.1))
    · intro j hj bj
      simpa [u,Coordinate.Units.eval,normalized] using
        ((bonus_bound ht.1 hy).2.trans (lost _ hj bj))
    · intro d hd bd
      change t^2*s*t^(2*d)+0 ≤ _
      rw [add_zero]
      apply pay_goal ht hn previous (4*d) (by omega) _
        (large_award ht.1 hl n b hd)
      change _ ≤ x*t^8
      rw [mul_comm (t^2),mul_assoc,← pow_add]
      exact mul_le_mul (eq ▸ le_add_of_nonneg_right he)
        (pow_le_pow_right₀ ht.1 (by omega)) (pow_pos h _).le (target_pos ht.1 hl _ _)
    · intro d _ _
      simpa [w,Coordinate.Units.eval] using
        mul_nonneg (pow_pos h n).le (baseline hk n (m-4*d)).1
    · intro z
      have q := (insured ht.1 (minimum t) n b z).trans
        (max_le_max (lost 2 (by decide) (by decide)) le_rfl)
      simpa [normalized,u,w,Coordinate.Units.eval] using q
  have q := f.opening hk (by omega) (by omega)
  change s * Series.price H t + e ≤ normalized k t n m at q
  rw [ht.2,mul_one,eq] at q
  exact q

theorem point_floor (hk : 0 < k) (ht : Root H t) (n : ℕ) (hm : 0 < m) :
    target t (minimum t) n (Strips.level m 6) ≤ normalized k t n m := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m im =>
    by_cases g : m ≤ 6
    · rw [Strips.level_small g,target,base,mul_one]
      exact minimum_le hk ht n hm
    induction n using Nat.strong_induction_on with
    | h n ino =>
      by_cases a : n ≤ 2
      · exact short hk ht a (by omega) _
      have step := Strips.level_pred (show 0 < 6 by decide) (Nat.lt_of_not_le g)
      rw [step]
      apply lower_step hk ht (by omega) (by omega)
      · intro z hz
        rw [← step]
        exact ino z hz
      intro j hj bj
      exact (target_mono ht.1 (min_pos ht.1) n
        (Strips.level_mono (Nat.sub_le_sub_left bj m) 6)).trans
          (im (m-j) (by omega) n (by omega))

theorem race_sandwich (hk : 0 < k) (ht : Root H t) (n : ℕ) (hm : 0 < m) :
    minimum t * Pascal.sum (increment (1/t)) n ((m-1)/6) ≤ t^n * F k n m ∧
      F k n m ≤ Bernoulli.race (1/t) n m :=
  ⟨point_floor hk ht n hm,race_bound hk ht n hm⟩

#print axioms lower_step
#print axioms race_sandwich
end DoubleSix.Contest
