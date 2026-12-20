import DoubleSix.Decay
import Mathlib.Data.Real.Archimedean

/-! Existence of the exponential price parameter using only elementary
order bounds and the least-upper-bound property of the real numbers. -/
namespace DoubleSix.Series

theorem near_one (n : ℕ) {z : ℝ} (hz : 1 < z) : ∃ a : ℝ, 1 < a ∧ a^n < z := by
  induction n generalizing z with
  | zero => exact ⟨z,hz,by rwa [pow_zero]⟩
  | succ n ih =>
    obtain ⟨y,hy,yz⟩ := exists_between hz
    have py := zero_lt_one.trans hy
    have r : 1 < z/y := (lt_div_iff₀ py).mpr (by rwa [one_mul])
    obtain ⟨x,hx,h⟩ := ih r
    have p := lt_min hx hy
    refine ⟨min x y,p,?_⟩
    rw [pow_succ]
    apply lt_of_le_of_lt _ ((lt_div_iff₀ py).mp h)
    exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans p.le) (min_le_left _ _) _)
      (min_le_right _ _) (zero_le_one.trans p.le)
      (pow_nonneg (zero_le_one.trans hx.le) _)

variable {H : Opening}

theorem Law.exists_root (law : Law H) : ∃! t, Root H t := by
  let S := {t : ℝ | 1 ≤ t ∧ price H t ≤ 1}
  have ok : (1:ℝ) ∈ S :=
    ⟨le_rfl,law.unit.le.trans (div_le_self zero_le_one one_le_two)⟩
  have nonempty : S.Nonempty := ⟨1,ok⟩
  have bdd : BddAbove S := by
    refine ⟨2,?_⟩
    rintro x ⟨hx,h⟩
    have u := (law.floor hx).trans h
    rw [← mul_div_assoc,mul_one] at u
    simpa only [one_mul] using (div_le_iff₀ zero_lt_two).mp u
  let t := sSup S
  have ht : 1 ≤ t := le_csSup bdd ok
  have pt := zero_lt_one.trans_le ht
  have fp := lt_of_lt_of_le (mul_pos pt (half_pos zero_lt_one)) (law.floor ht)
  have lower : 1 ≤ price H t := by
    apply le_of_not_gt
    intro g
    have y : 1 < 1/price H t := (lt_div_iff₀ fp).mpr (by rwa [one_mul])
    obtain ⟨r,hr,h⟩ := near_one 6 y
    have big : t < t*r := by simpa only [mul_one] using mul_lt_mul_of_pos_left hr pt
    have mem : t*r ∈ S := by
      refine ⟨ht.trans big.le,?_⟩
      have u := law.ceiling pt.le big.le
      rw [mul_pow,mul_assoc] at u
      exact (le_of_mul_le_mul_left u (pow_pos pt _)).trans ((lt_div_iff₀ fp).mp h).le
    exact (not_le_of_gt big) (le_csSup bdd mem)
  have upper : price H t ≤ 1 := by
    apply le_of_not_gt
    intro g
    obtain ⟨r,hr,h⟩ := near_one 6 g
    have pr := zero_lt_one.trans hr
    have small : t/r < t := (div_lt_iff₀ pr).mpr (by
      simpa only [mul_one] using mul_lt_mul_of_pos_left hr pt)
    have bound : t ≤ t/r := by
      apply csSup_le nonempty
      rintro x ⟨hx,low⟩
      have px := zero_lt_one.trans_le hx
      have le : x ≤ t := le_csSup bdd (show x ∈ S from ⟨hx,low⟩)
      have u := (law.ceiling px.le le).trans (mul_le_mul_of_nonneg_left low (pow_pos pt _).le)
      rw [mul_one] at u
      rw [le_div_iff₀ pr]
      apply le_of_not_gt
      intro a
      have g1 := pow_lt_pow_left₀ a pt.le (by decide : 6 ≠ 0)
      rw [mul_pow] at g1
      exact (not_le_of_gt g1) ((mul_le_mul_of_nonneg_left h.le (pow_pos px _).le).trans u)
    exact (not_le_of_gt small) bound
  have ht' : Root H t := ⟨ht,upper.antisymm lower⟩
  exact ⟨t,ht',fun u hu => law.unique hu ht'⟩

theorem Sequence.decay {P} (s : Sequence H P) :
    ∃ t : ℝ, Root H t ∧ 2 ≤ t^6 ∧ t ≤ 2 ∧
      ∀ n, t^n * P n ≤ 1 ∧ 1 ≤ t^(n+5) * P n := by
  obtain ⟨t,ht,_⟩ := s.exists_root
  exact ⟨t,ht,(s.range ht).1,(s.range ht).2,s.geometric ht⟩

#print axioms Law.exists_root
#print axioms Sequence.decay
end DoubleSix.Series
