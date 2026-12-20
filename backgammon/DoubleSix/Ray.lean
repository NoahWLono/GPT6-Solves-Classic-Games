import DoubleSix.Segment

/-! Certify a one-sided bound from an outer bound and strict comparison
on the open segment. No fixed-point hypothesis on the inner bound or
global contraction of the normalized operator is needed. -/
namespace DoubleSix.Ray
open DoubleSix.Segment Finset
variable {S : Type}

theorem compare [Fintype S] {F : (S → ℝ) → S → ℝ} (m : Monotone F)
    {x a w : S → ℝ} (fixed : F x = x) (gap : ∀ s, w s < a s) (cover : w ≤ x)
    (step : ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ i, x i < a i → line t a w i < F (line t a w) i) :
    a ≤ x := by
  classical
  intro j
  by_contra! bad
  let r (s : S) := (a s-x s)/(a s-w s)
  obtain ⟨i,_,hi⟩ := exists_max_image univ r ⟨j,mem_univ _⟩
  have den (s : S) := sub_pos.mpr (gap s)
  have scale : 0 < r i := lt_of_lt_of_le (div_pos (sub_pos.mpr bad) (den j)) (hi j (mem_univ _))
  have unit : r i ≤ 1 := (div_le_iff₀ (den i)).mpr (by linarith [cover i])
  have below : line (r i) a w ≤ x := by
    intro s
    have b := (div_le_iff₀ (den s)).mp (hi s (mem_univ _))
    unfold line mix
    linarith
  have eq : r i * (a i-w i) = a i-x i := div_mul_cancel₀ _ (den i).ne'
  have hi : x i < a i := by linarith [mul_pos scale (den i)]
  have h := (step _ scale unit i hi).trans_le (m below i)
  rw [fixed] at h
  unfold line mix at h
  linarith

variable {a b d e t : ℝ}

theorem slope (ht : 0 < t) (le : t ≤ 1) (ab : a ≤ b) (de : d < e) :
    mix t a d < mix t b e :=
  add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ab (sub_nonneg.mpr le))
    (mul_lt_mul_of_pos_left de ht)

/-- a,d are doubled roll prices at the inner and outer bounds. b,e
are candidate upper bounds including the option to double. -/
structure Pass (a b d e : ℝ) : Prop where
  inner : min 1 a ≤ b
  rise : b < e
  low : b < 1 → d ≤ 1 → d < e
  high : b < 1 → 1 < d → (1-b)*(d-a) < (1-a)*(e-b)

theorem cap (h : Pass a b d e) (ht : 0 < t) (le : t ≤ 1) :
    min 1 (mix t a d) < mix t b e := by
  by_cases hb : 1 ≤ b
  · have g := slope ht le hb (hb.trans_lt h.rise)
    have u : mix t 1 1 = 1 := by unfold mix; ring
    exact lt_of_le_of_lt (min_le_left _ _) (u ▸ g)
  have h1 := lt_of_not_ge hb
  have ab : a ≤ b := (min_le_iff.mp h.inner).resolve_left hb
  rcases le_or_gt d 1 with hd|hd
  · exact lt_of_le_of_lt (min_le_right _ _) (slope ht le ab (h.low h1 hd))
  by_contra! nope
  obtain ⟨u,v⟩ := le_min_iff.mp nope
  have g : 0 < (1-a)*(e-b)-(1-b)*(d-a) := sub_pos.mpr (h.high h1 hd)
  have w := mul_pos ht g
  have st : 0 ≤ (b-a)*(1-mix t b e) := mul_nonneg (sub_nonneg.mpr ab) (sub_nonneg.mpr u)
  have opp := mul_nonneg (sub_nonneg.mpr h1.le) (sub_nonneg.mpr v)
  unfold mix at st opp
  linarith

theorem security (ht : 0 < t) (le : t ≤ 1) (ab : b ≤ min 1 a) (de : e < min 1 d) :
    mix t b e < min 1 (mix t a d) := by
  have u := slope ht le (le_min_iff.mp ab).1 (lt_min_iff.mp de).1
  have eq : mix t 1 1 = 1 := by unfold mix; ring
  exact lt_min (eq ▸ u) (slope ht le (le_min_iff.mp ab).2 (lt_min_iff.mp de).2)

#print axioms compare
#print axioms cap
end DoubleSix.Ray
