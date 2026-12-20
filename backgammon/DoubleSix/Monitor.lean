import DoubleSix.Plan

/-! An exact choice at each maximizing gate. Continue on ties at the
opponent's gates. Switch, once, on a strictly adverse opponent decision. -/
namespace DoubleSix.Monitor
open DoubleSix.Piecewise DoubleSix.Plan

variable {S : Type} (p : S → Expr S) (x w : S → ℚ) (n : ℕ)

def branch (e f : Expr S) (stay : Plan.Tree S) : Plan.Tree S :=
  if Piecewise.read x f < Piecewise.read x e then greedy w (fallback p n) e else stay

def play : Expr S → Plan.Tree S
  | .number q => .prize q
  | .state i => .later i
  | .scale q a => .scale q (play a)
  | .add a b => .add (play a) (play b)
  | .pick true a b =>
    .fork (branch p x w n a b (play a)) (branch p x w n b a (play b))
  | .pick false a b =>
    if Piecewise.read x b ≤ Piecewise.read x a ∧ Piecewise.read w b ≤ Piecewise.read w a
    then play a else play b

noncomputable def H (s : S) : ℝ := (x s : ℝ) - w s

def Protect (z : Plan.Tree S) (v u : ℝ) : Prop :=
  Legal z ∧ v ≤ guarantee (Piecewise.cast x) z ∧ risk (H x w) z ≤ v - u

variable (ok : ∀ s, Positive (p s))
  (covered : ∀ s, w s ≤ Search.horizon p n s) (narrow : ∀ s, w s ≤ x s)

include ok covered narrow in
theorem branch_safe {e f : Expr S} (he : Positive e) (hf : Positive f)
    {t : Plan.Tree S} (ht : Protect x w t (Piecewise.read x e) (Piecewise.read w e))
    (fund : Piecewise.read x f < Piecewise.read x e → Piecewise.read x f ≤ Piecewise.read w e) :
    Protect x w (branch p x w n e f t) ((min (Piecewise.read x e) (Piecewise.read x f)) : ℚ)
      ((min (Piecewise.read w e) (Piecewise.read w f)) : ℚ) := by
  unfold branch
  split
  · rename_i h
    obtain ⟨leg,rest⟩ := leave p ok w n covered e he
    rw [min_eq_right h.le]
    refine ⟨leg,(Rat.cast_le.mpr (fund h)).trans (rest _).1,?_⟩
    rw [(rest _).2]
    apply sub_nonneg.mpr
    have a := Piecewise.monotone f hf
      (show Piecewise.cast w ≤ Piecewise.cast x from fun s => Rat.cast_le.mpr (narrow s))
    rw [← agree,← agree] at a
    exact (Rat.cast_le.mpr (min_le_right _ _)).trans a
  · rename_i h
    rw [min_eq_left (le_of_not_gt h)]
    exact ⟨ht.1,ht.2.1,ht.2.2.trans
      (sub_le_sub_left (Rat.cast_le.mpr (min_le_left _ _)) _)⟩

include ok covered narrow in
theorem protected_play (e : Expr S) (he : Positive e) (safe : Safe (Piecewise.cast x) (Piecewise.cast w) e) :
    Protect x w (play p x w n e) (Piecewise.read x e) (Piecewise.read w e) := by
  induction e with
  | state i => exact ⟨trivial,le_rfl,le_rfl⟩
  | number q =>
    refine ⟨trivial,le_rfl,?_⟩
    simp [risk,play,Piecewise.read]
  | scale q a ih =>
    obtain ⟨leg,h,g⟩ := ih he.2 safe
    have nonneg : (0:ℝ) ≤ q := Rat.cast_nonneg.mpr he.1
    refine ⟨⟨he.1,leg⟩,?_,?_⟩
    · simp only [play,guarantee,Piecewise.read,Rat.cast_mul]
      exact mul_le_mul_of_nonneg_left h nonneg
    · simp only [play,risk,Piecewise.read,Rat.cast_mul,← mul_sub]
      exact mul_le_mul_of_nonneg_left g nonneg
  | add a b l r =>
    obtain ⟨la,ha,ga⟩ := l he.1 safe.1
    obtain ⟨lb,hb,gb⟩ := r he.2 safe.2
    refine ⟨⟨la,lb⟩,?_,?_⟩
    · simp only [play,guarantee,Piecewise.read,Rat.cast_add]
      exact add_le_add ha hb
    · simp only [play,risk,Piecewise.read,Rat.cast_add]
      linarith
  | pick low a b l r =>
    have la := l he.1 safe.1
    have lb := r he.2 safe.2.1
    have gates := safe.2.2
    simp only [Segment.Align,← agree,Rat.cast_lt,Rat.cast_le] at gates
    cases low
    · simp only [play,Piecewise.read,Bool.false_eq_true,if_false]
      split
      · rename_i ab
        rw [max_eq_left ab.1,max_eq_left ab.2]
        exact la
      · rename_i nab
        have ba := gates.1.resolve_right nab
        rw [max_eq_right ba.1,max_eq_right ba.2]
        exact lb
    · have h := branch_safe p x w n ok covered narrow he.1 he.2 la gates.2.2
      have g := branch_safe p x w n ok covered narrow he.2 he.1 lb gates.2.1
      rw [min_comm (Piecewise.read x b),min_comm (Piecewise.read w b)] at g
      simp only [play,Piecewise.read,if_true]
      exact ⟨⟨h.1,g.1⟩,le_min h.2.1 g.2.1,max_le h.2.2 g.2.2⟩

def policy (c : Search.Proof S) (s : S) : Plan.Tree S := play p c.x c.w c.n (p s)

structure Local (t : S → Plan.Tree S) (a h : S → ℝ) : Prop where
  legal : ∀ s, Legal (t s)
  security : ∀ s, a s ≤ guarantee a (t s)
  pos : ∀ s, 0 < h s
  drift : ∀ s, risk h (t s) < h s

include ok in
theorem policy_correct (c : Search.Proof S) (valid : Search.Valid p c) :
    Local (policy p c) (Piecewise.cast c.x) (H c.x c.w) := by
  have link (s : S) := valid s
  simp only [← Search.exact_step,← Search.exact_horizon,Piecewise.cast,
    Rat.cast_inj,Rat.cast_lt,Rat.cast_le] at link
  have m (s : S) := protected_play p c.x c.w c.n ok
    (fun i => (link i).2.2.2.2) (fun i => (link i).2.2.1.le)
    (p s) (ok s) (valid s).1
  have e (s : S) : Piecewise.read c.x (p s) = c.x s := (link s).2.1
  refine ⟨fun s => (m s).1,?_,fun s => sub_pos.mpr (Rat.cast_lt.mpr (link s).2.2.1),?_⟩
  · intro s
    have h := (m s).2.1
    rw [e] at h
    exact h
  · intro s
    have z := (m s).2.2
    rw [e] at z
    exact z.trans_lt (sub_lt_sub_left (Rat.cast_lt.mpr (link s).2.2.2.1) _)

#print axioms policy_correct
end DoubleSix.Monitor
