import DoubleSix.TiltThreshold

/-! The sharp boundary for the comparison method bounds the actual
critical ratio, which may be smaller. -/
namespace DoubleSix.Tilt
open DoubleSix.Contest DoubleSix.Stakes

variable {U V : ℕ} {a b : ℝ}

theorem above_mono (up : Split.Above a) (e : a ≤ b) : Split.Above b := by
  by_cases t : 11/10 ≤ b
  · exact Or.inl t
  rcases up with h | ⟨one,h⟩
  · exact Or.inl (h.trans e)
  refine Or.inr ⟨one.trans e,?_⟩
  have d := mul_nonneg (sub_nonneg.mpr e) (show 0 ≤ 176-40*(a+b) by linarith only [e,t])
  unfold Split.disc at *
  linarith only [d,h]

theorem not_above : ¬Split.Above critical := by
  intro good
  obtain ⟨a,e,below,s⟩ := Split.choose good
  obtain ⟨u,v,hv,left,right⟩ := between (zero_le_one.trans s.low) below
  have pos : 0 < Split.disc a := by
    have d := s.low
    have t := s.step
    exact lt_of_lt_of_le (by positivity) s.room
  have z : v ≤ u := by
    exact_mod_cast (one_le_div (Nat.cast_pos.mpr hv)).mp (s.low.trans left.le)
  have rate : Rates u v := geometric hv (above_mono (Or.inr ⟨s.low,pos⟩) left.le)
  exact not_lt_of_ge (lower_rate hv z rate) right

theorem quadratic : critical < 11/10 ∧ Split.disc critical ≤ 0 :=
  ⟨lt_of_not_ge fun h => not_above (Or.inl h),
    le_of_not_gt fun h => not_above (Or.inr ⟨start,h⟩)⟩

theorem decimal : critical < 109773/100000 := by
  apply lt_of_not_ge
  intro h
  exact not_above (above_mono (Or.inr (by norm_num [Split.disc])) h)

theorem negative_test (a : critical < b) (small : b ≤ 2) :
    ∃ h, W h b < 0 := by
  by_contra! g
  exact not_lt_of_ge (passes.le ⟨start.trans a.le,small,g⟩) a

theorem phase (hv : 0 < V) (high : critical < U/(V:ℝ)) :
    Rates U V := by
  let w := min (U/(V:ℝ)) 2
  let r := (critical+w)/2
  have cap := quadratic.1
  have c : critical < w := lt_min high (by linarith)
  have u : critical < r := by unfold r; linarith only [c]
  have t : r < w := by unfold r; linarith only [c]
  obtain ⟨h,H⟩ := negative_test u (t.le.trans (min_le_right _ _))
  exact match_upper (start.trans u.le) ((lt_div_iff₀ (Nat.cast_pos.mpr hv)).mp
    (t.trans_le (min_le_left _ _))) H.le

theorem honest_lower {k n m N : ℕ} (hk : 0 < k) (Nk : N ≤ 2^k) (nN : n ≤ N) (mN : m ≤ N) :
    critical*m-n ≤ 14*N*F k n m := threshold_lower hk Nk nN mN

#print axioms decimal
#print axioms quadratic
#print axioms phase
#print axioms honest_lower
end DoubleSix.Tilt
