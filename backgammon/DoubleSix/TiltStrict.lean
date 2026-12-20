import DoubleSix.TiltRational

/-! Strict separation of the actual phase boundary from the best
slope possible in the simultaneous comparison language. -/
namespace DoubleSix.Tilt
open DoubleSix.Rational DoubleSix.Stakes.Split

theorem descent (a b : ℕ) (small : a.Coprime b) (eq : a^2 = 6*b^2) : False := by
  have ae : Even a := (Nat.even_pow.mp (show Even (a^2) by
    rw [eq]
    exact Nat.even_mul.mpr (Or.inl (by decide)))).1
  obtain ⟨m,c⟩ := ae
  have z : 2*m^2 = 3*b^2 := by
    rw [c,show (m+m)^2=4*m^2 by ring] at eq
    omega
  have be : Even b := by
    have p : Even (3*b^2) := z ▸ Nat.even_mul.mpr (Or.inl (by decide : Even 2))
    exact (Nat.even_pow.mp ((Nat.even_mul.mp p).resolve_left (by decide))).1
  have bd : 2 ∣ b := Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp be)
  have ad : 2 ∣ a := ⟨m,by omega⟩
  have e := Nat.dvd_gcd ad bd
  rw [small.gcd_eq_one] at e
  exact (by decide : ¬2 ∣ 1) e

theorem nonsquare {z : ℝ} (rat : RatValue z) (pos : 0 ≤ z) (sq : z^2=6) : False := by
  obtain ⟨q,rfl⟩ := rat
  have a := Rat.num_nonneg.mpr (Rat.cast_nonneg.mp pos)
  have b : (q.num.natAbs:ℝ) = q.num := by rw [← Int.cast_natCast,Int.natAbs_of_nonneg a]
  rw [Rat.cast_def,← b,div_pow] at sq
  have n : (q.den:ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  exact descent _ _ q.reduced (by exact_mod_cast (div_eq_iff (pow_ne_zero 2 n)).mp sq)

theorem strictly_below : critical < 11/10 ∧ disc critical < 0 := by
  refine ⟨quadratic.1,lt_of_le_of_ne quadratic.2 ?_⟩
  intro h
  have a : RatValue ((44-20*critical)/9) := by
    obtain ⟨r,e⟩ := critical_rat
    exact ⟨(44-20*r)/9,by push_cast; rw [e]⟩
  apply nonsquare a (by linarith [stop])
  unfold disc at h
  linarith only [h]

#print axioms strictly_below
end DoubleSix.Tilt
