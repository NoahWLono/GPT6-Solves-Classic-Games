import DoubleSix.Strict

/-! Local certificates for extremal solutions. The fixed point at the
origin of the segment need not be the only fixed point of the map. -/
namespace DoubleSix.Segment
open Finset Filter Topology Set
variable {S : Type}

noncomputable def mix (t u v : ℝ) := (1-t)*u + t*v
noncomputable def line (t : ℝ) (x y : S → ℝ) (s : S) := mix t (x s) (y s)

/-- The test vector is below a known fixed point x. A single segment
calculation proves that the candidate a is below x as well. -/
theorem compare [Fintype S] {F : (S → ℝ) → S → ℝ} (m : Monotone F)
    {x a w : S → ℝ} (target : F x = x) (fixed : F a = a)
    (gap : ∀ s, w s < a s) (strict : ∀ s, w s < F w s) (cover : w ≤ x)
    (affine : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → F (line t a w) = line t (F a) (F w)) :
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
  have h := m below i
  rw [affine _ scale.le unit,target,fixed] at h
  unfold line mix at h
  linarith [mul_pos scale (sub_pos.mpr (strict i))]

def Align (a b c d : ℝ) := (a ≤ b ∧ c ≤ d) ∨ (b ≤ a ∧ d ≤ c)

theorem mix_mono {a b c d t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1)
    (ab : a ≤ b) (cd : c ≤ d) : mix t a c ≤ mix t b d :=
  add_le_add (mul_le_mul_of_nonneg_left ab (sub_nonneg.mpr h))
    (mul_le_mul_of_nonneg_left cd ht)

theorem mix_max {a b c d t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) (safe : Align a b c d) :
    max (mix t a c) (mix t b d) = mix t (max a b) (max c d) := by
  rcases safe with ⟨x,y⟩|⟨x,y⟩
  · rw [max_eq_right (mix_mono ht h x y),max_eq_right x,max_eq_right y]
  · rw [max_eq_left (mix_mono ht h x y),max_eq_left x,max_eq_left y]

theorem mix_min {a b c d t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1) (safe : Align a b c d) :
    min (mix t a c) (mix t b d) = mix t (min a b) (min c d) := by
  rcases safe with ⟨x,y⟩|⟨x,y⟩
  · rw [min_eq_left (mix_mono ht h x y),min_eq_left x,min_eq_left y]
  · rw [min_eq_right (mix_mono ht h x y),min_eq_right x,min_eq_right y]

theorem align_near {f g : (S → ℝ) → ℝ} (cf : Continuous f) (cg : Continuous g)
    (v : S → ℝ) : ∀ᶠ w in 𝓝 v, Align (f v) (g v) (f w) (g w) := by
  rcases lt_trichotomy (f v) (g v) with l|e|r
  · exact ((cf.tendsto _).eventually_lt (cg.tendsto _) l).mono fun _ h => .inl ⟨l.le,h.le⟩
  · exact Eventually.of_forall fun w => (le_total (f w) (g w)).elim
      (fun x => .inl ⟨e.le,x⟩) (fun x => .inr ⟨e.ge,x⟩)
  · exact ((cg.tendsto _).eventually_lt (cf.tendsto _) r).mono fun _ h => .inr ⟨r.le,h.le⟩

#print axioms compare
end DoubleSix.Segment
