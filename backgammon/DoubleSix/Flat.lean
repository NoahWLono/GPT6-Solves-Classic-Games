import DoubleSix.Exposure

/-! A sufficiently late normalized score window is uniformly close to a
constant. Convergence here is derived from a finite test at the root. -/
namespace DoubleSix.Series

theorem Exposure.flat {H : Opening} {P : Reward} {t : ℝ}
    (e : Exposure (weighted H t) (1/t^5))
    (s : Sequence H P) (root : Root H t) {ε : ℝ} (pe : 0 < ε) :
    ∃ N l u, 1/t^5 ≤ l ∧ u ≤ 1 ∧ u-l ≤ ε ∧
      ∀ i, N ≤ i → l ≤ normalized P t i ∧ normalized P t i ≤ u := by
  have pt := zero_lt_one.trans_le root.1
  have pf := div_pos zero_lt_one (pow_pos pt 5)
  obtain ⟨a,atom⟩ := e.atom pf
  have below : 1-a^6 < 1 := sub_lt_self _ (pow_pos atom.pos _)
  obtain ⟨k,small⟩ := exists_pow_lt_of_lt_one pe below
  obtain ⟨l,u,ll,uu,w,width⟩ := s.width root atom k
  have q := pow_le_one₀ atom.pos.le atom.cap (n:=6)
  have nn := pow_nonneg (sub_nonneg.mpr q) k
  have d := mul_le_mul_of_nonneg_left (sub_le_self (1:ℝ) pf.le) nn
  rw [mul_one,← width] at d
  refine ⟨6*k,l,u,ll,uu,d.trans small.le,?_⟩
  intro i hi
  have t := ((atom.bias (s.rescale root)).persist ll uu w (i-6*k)).1
  exact t i (by omega) (by omega)

theorem Exposure.close {H : Opening} {P : Reward} {t : ℝ}
    (e : Exposure (weighted H t) (1/t^5))
    (s : Sequence H P) (root : Root H t) {ε : ℝ} (pe : 0 < ε) :
    ∃ N l u, 1/t^5 ≤ l ∧ u ≤ 1 ∧ u-l ≤ ε ∧
      ∀ n, N ≤ n → ∀ j, Award j →
        l*t^j ≤ t^n * window P n j ∧ t^n * window P n j ≤ u*t^j := by
  obtain ⟨N,l,u,ll,uu,w,h⟩ := e.flat s root pe
  refine ⟨N+6,l,u,ll,uu,w,?_⟩
  rintro n hn j ⟨_,hi⟩
  have p := pow_nonneg (zero_le_one.trans root.1) j
  have z := h (n-j) (by omega)
  have eq : normalized P t (n-j) * t^j = t^n * window P n j := by
    rw [normalized,mul_right_comm,← pow_add,Nat.sub_add_cancel (by omega : j ≤ n)]
    rfl
  rw [← eq]
  exact ⟨mul_le_mul_of_nonneg_right z.1 p,mul_le_mul_of_nonneg_right z.2 p⟩

#print axioms Exposure.close
end DoubleSix.Series
