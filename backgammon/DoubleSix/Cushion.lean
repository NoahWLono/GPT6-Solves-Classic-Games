import DoubleSix.Credit

/-! End effects. Even a win with the largest local multiplier cannot
overdraw the match value of one. Scores one and two have direct estimates. -/
namespace DoubleSix.Pascal
open DoubleSix.Contest

variable {p t : ℝ} {n : ℕ}

theorem radius (hp : 0 ≤ p) (hu : p ≤ 1) :
    5/6 ≤ 1-increment p ∧ p ≤ 1-increment p ∧ p ≤ (1-increment p)^2 := by
  let a := increment p
  have e : 6*a ≤ 1-p^2 := by
    dsimp [a,increment]
    linarith only [mul_nonneg (pow_nonneg hp 6) (cut hp hu 2)]
  have q : 2*a ≤ 1-p := by linarith only [e,sub_nonneg.mpr hu,sq_nonneg (1-p)]
  have z : 0 ≤ a := increment_pos hp hu
  change 5/6 ≤ 1-a ∧ p ≤ 1-a ∧ p ≤ (1-a)^2
  exact ⟨by linarith [sq_nonneg p],by linarith,by linarith [sq_nonneg a]⟩

theorem mass (hp : 0 ≤ p) (hu : p ≤ 1) (n b : ℕ) :
    (1-increment p)^n * sum (increment p) n b ≤ 1 := by
  rw [as_race]
  have h : 0 ≤ 1-increment p := (by norm_num : (0:ℝ) ≤ 5/6).trans (radius hp hu).1
  have u := Bernoulli.left h (sub_le_self _ (increment_pos hp hu)) (b+1) (Nat.zero_le n)
  simpa only [Bernoulli.race.eq_1] using u

theorem first_two (ht : 1 ≤ t) (hn : n ≤ 2) (b : ℕ) :
    sum (increment (1/t)) n b ≤ t := by
  obtain ⟨hp,hu⟩ := Bernoulli.bounds ht
  have z := increment_pos hp hu
  have x := (rows z b hn)
  have m := (mul_le_mul_of_nonneg_right (radius hp hu).2.2
    (nonneg z 2 b)).trans (mass hp hu 2 b)
  rw [one_div,inv_mul_le_iff₀ (positive ht),mul_one] at m
  apply x.trans
  simpa only [one_div] using m

theorem later (ht : 1 ≤ t) (i b : ℕ) :
    sum (increment (1/t)) (i+3) b ≤ 2*t^i := by
  obtain ⟨hp,hu⟩ := Bernoulli.bounds ht
  let q := 1-increment (1/t)
  obtain ⟨r,s,_⟩ := radius hp hu
  have m : (1:ℝ)/2 ≤ q^3 :=
    (by norm_num : (1:ℝ)/2 ≤ (5/6)^3).trans (pow_le_pow_left₀ (by norm_num) r _)
  have u : (1:ℝ)/2*(1/t)^i ≤ q^(i+3) := by
    rw [pow_add,mul_comm]
    exact mul_le_mul (pow_le_pow_left₀ hp s _) m (by norm_num) (pow_nonneg (hp.trans s) _)
  have h := (mul_le_mul_of_nonneg_right u (nonneg (increment_pos hp hu) (i+3) b)).trans
    (mass hp hu (i+3) b)
  rw [one_div_pow,one_div_mul_one_div,one_div,inv_mul_le_iff₀
    (mul_pos zero_lt_two (pow_pos (positive ht) i)),mul_one] at h
  exact h

theorem ceiling (ht : 1 ≤ t) (hn : 3 ≤ n) (b : ℕ) :
    target t (minimum t) n b * t^8 ≤ t^n := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [add_comm 3 i]
  have h := positive ht
  have hl : 0 ≤ minimum t := by unfold minimum; positivity
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (later ht i b) hl) (pow_pos h 8).le) ?_
  unfold minimum
  rw [pow_add]
  apply le_of_eq
  field_simp
  ring

#print axioms first_two
#print axioms ceiling
end DoubleSix.Pascal
