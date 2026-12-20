import DoubleSix.TiltCurve
import DoubleSix.TiltCompare

/-! Quantitative lower estimate on and around the critical ray. -/
namespace DoubleSix.Tilt
open DoubleSix.Contest

variable {n m k N : ℕ} {r h d t : ℝ}

theorem outside_top (tt : t ≤ 1) (hp : 0 ≤ h) (above : h ≤ d) :
    sheet d h t ≤ d := by
  unfold sheet
  have sub := (sub_nonneg.mpr tt)
  linarith only [mul_nonneg sub (sub_nonneg.mpr above),mul_nonneg (sq_nonneg (1-t)) hp]

theorem outside_low (ht : 0 ≤ t) (hp : 0 ≤ h) (below : d ≤ -h) :
    sheet d h t ≤ 0 := by
  unfold sheet
  linarith only [mul_nonneg ht (sub_nonneg.mpr below),mul_nonneg (sq_nonneg t) hp]

theorem point {d h : ℝ} (hp : 0 < h) (a : -h ≤ d) (b : d ≤ h) :
    ∃ u, 0 ≤ u ∧ u ≤ 1 ∧ d+h=2*u*h := by
  refine ⟨(d+h)/(2*h),div_nonneg (by linarith) (by positivity),
    (div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  rw [mul_comm 2, mul_assoc,div_mul_cancel₀ _ (by positivity)]

theorem curved (lo : 1 ≤ r) (hi : r ≤ 2) (n m : ℕ) (t : ℝ) (ht : 0 ≤ t) (tt : t ≤ 1) :
    sheet (r*m-n) (width r m) t ≤ bank r n m := by
  suffices base : ∀ z i j : ℕ, i+j < z → ∀ u, 0 ≤ u → u ≤ 1 →
      sheet (r*j-i) (width r j) u ≤ bank r i j from base (n+m+1) n m (by omega) t ht tt
  intro z
  induction z with
  | zero => intro i j l; omega
  | succ z prev =>
    intro i j len a ap ah
    have rp := zero_le_one.trans lo
    have hp : 0 ≤ width r j := mul_nonneg rp (Real.sqrt_nonneg _)
    rcases le_total (width r j) (r*j-i) with high|high
    · exact (outside_top ah hp high).trans (bank_lower lo hi _ _)
    rcases le_total (r*j-i) (-width r j) with low|low
    · exact (outside_low ap hp low).trans (bank_cap lo hi _ _).1
    by_cases e : j ≤ 1
    · have w : width r j = 0 := by simp [width,Nat.sub_eq_zero_of_le e]
      exact (outside_top ah hp (by rw [w] at low ⊢; simpa using low)).trans
        (bank_lower lo hi _ _)
    by_cases zero : i=0
    · subst i
      have t : width r j ≤ r*j := by
        apply mul_le_mul_of_nonneg_left _ rp
        apply (Real.sqrt_le_iff).mpr
        exact ⟨Nat.cast_nonneg _, by exact_mod_cast
          (show j-1 ≤ j^2 from (Nat.sub_le _ _).trans (Nat.le_self_pow (by decide : 2 ≠ 0) j))⟩
      exact (outside_top ah hp (by simpa using t)).trans (bank_lower lo hi _ _)
    have pos := width_pos lo (show 1 < j by omega)
    obtain ⟨u,up,uh,mid⟩ := point pos low high
    refine (highest hp mid a).trans ?_
    have plus := prev (i-1) j (by omega) u up uh
    have price : sheet (r*j-i) (width r j) u + u ≤ bank r (i-1) j := by
      rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one] at plus
      unfold sheet at *
      linarith only [plus]
    obtain ⟨le,paid⟩ := width_cost (m:=j) (a:=1) (b:=1) lo le_rfl
    rw [Nat.cast_one,mul_one] at paid
    obtain ⟨v,vp,vh,loss⟩ := pay_width pos le paid up uh mid rp
    have minus := prev i (j-1) (by omega) v vp vh
    rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one,
      show r*((j:ℝ)-1)-i = r*j-i-r by ring] at minus
    have rec := bank_balance lo (i-1) (j-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ j),Nat.sub_add_cancel (by omega : 1 ≤ i)] at rec
    apply le_of_mul_le_mul_left _ (show 0 < r+1 by linarith)
    linarith only [rec,mul_le_mul_of_nonneg_left price rp,loss.trans minus]

theorem band (hk : 0 < k) (Nk : N ≤ 2^k) (nN : n ≤ N) (mN : m ≤ N)
    (ht : 0 ≤ t) (tt : t ≤ 1) :
    t*(critical*m-n)+t*(1-t)*width critical m ≤ 14*N*F k n m :=
  (curved start stop n m t ht tt).trans (at_critical hk Nk nN mN)

theorem boundary (hk : 0 < k) (Nk : N ≤ 2^k) (nN : n ≤ N) (mN : m ≤ N)
    (center : (n:ℝ) = critical*m) :
    critical * Real.sqrt ((m-1 : ℕ) : ℝ) ≤ 56*N*F k n m := by
  have h := band hk Nk nN mN (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  rw [width] at h
  linarith only [h,center]

theorem critical_score (hk : 0 < k) (nk : n ≤ 2^k) (mp : 0 < m)
    (center : (n:ℝ) = critical*m) :
    Real.sqrt ((m-1 : ℕ) : ℝ) / (56*m) ≤ F k n m := by
  have msmall : (m:ℝ) ≤ n := by
    rw [center]
    exact le_mul_of_one_le_left (Nat.cast_nonneg _) start
  have h := boundary hk nk le_rfl (Nat.cast_le.mp msmall) center
  rw [center] at h
  apply (div_le_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (zero_lt_one.trans_le start)
  linarith only [h]

#print axioms critical_score
#print axioms curved
#print axioms band
#print axioms boundary
end DoubleSix.Tilt
