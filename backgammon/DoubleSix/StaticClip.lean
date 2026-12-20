import DoubleSix.StaticDice

/-! Composing two offer equations gives one clipped affine function.
When the rolling floor exceeds the pass price the interval degenerates. -/
namespace DoubleSix.PassBlock
noncomputable section

def clip (a b x : ℝ) := max a (min b x)

theorem clip_mono (a b : ℝ) : Monotone (clip a b) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem clip_mem {a b : ℝ} (h : a ≤ b) (x : ℝ) :
    a ≤ clip a b x ∧ clip a b x ≤ b := ⟨le_max_left _ _,max_le h (min_le_left _ _)⟩

theorem narrower {a b c d : ℝ} (ha : a ≤ c) (hb : d ≤ b) (x : ℝ) :
    clip c d (clip a b x) = clip c d x := by
  unfold clip
  rw [min_max_distrib_left,← max_assoc,max_eq_left ((min_le_right _ _).trans ha),
    ← min_assoc,min_eq_left hb]

theorem nested {a b : ℝ} (h : a ≤ b) (c d x : ℝ) :
    clip a b (clip c d x) = clip (clip a b c) (clip a b d) x := by
  have g := clip_mono a b
  rw [← narrower (clip_mem h c).1 (clip_mem h d).2 x]
  change clip a b (max c (min d x)) = _
  rw [g.map_max,g.map_min]
  rfl

theorem flip_clip {f : ℝ → ℝ} (h : Antitone f) {a b : ℝ} (k : a ≤ b) (x : ℝ) :
    f (clip a b x) = clip (f b) (f a) (f x) := by
  unfold clip
  rw [h.map_max,h.map_min,min_max_distrib_left,min_eq_right (h k)]

def line (m p x : ℝ) := 2*(m-p*x)
def row (u m p x : ℝ) := clip u (max u 1) (line m p x)

theorem row_eq (u m p x : ℝ) :
    row u m p x = max u (min 1 (2*(m-p*x))) := by
  unfold row clip line
  rw [min_max_distrib_right,← max_assoc,max_eq_left (min_le_left _ _)]

theorem falling (m : ℝ) {p : ℝ} (pos : 0 ≤ p) : Antitone (line m p) := by
  intro a b le
  unfold line
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left le pos) _) (by norm_num)

theorem antitone (u m : ℝ) {p : ℝ} (pos : 0 ≤ p) : Antitone (row u m p) :=
  fun _ _ le => clip_mono _ _ (falling m pos le)

theorem compose (u v m n : ℝ) {p q : ℝ} (pos : 0 ≤ p) (x : ℝ) :
    row u m p (row v n q x) =
    clip (row u m p (max v 1)) (row u m p v) (2*m-4*p*n+4*(p*q)*x) := by
  unfold row
  rw [flip_clip (falling m pos) (le_max_left _ _),nested (le_max_left _ _)]
  have eq : line m p (line n q x) = 2*m-4*p*n+4*(p*q)*x := by unfold line;ring
  rw [eq]

#print axioms compose
end
end DoubleSix.PassBlock
