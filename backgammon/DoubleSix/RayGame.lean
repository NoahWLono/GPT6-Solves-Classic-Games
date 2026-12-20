import DoubleSix.RayRoll

/-! Bind the comparison rule to the normalized money operator of the
standard game, including arbitrary legal alternatives after a take. -/
namespace DoubleSix.Ray
open DoubleSix.Segment DoubleSix.Unlimited
variable {j : Bool} {s : Node} {a w x : Node → ℝ} {t c d : ℝ}

def Rolls (j : Bool) (s : Node) (a w : Node → ℝ) :=
  ∃ c d, Test j s a w c d ∧ a s ≤ c ∧ w s < d

def Offers (j : Bool) (s : Node) (a w : Node → ℝ) :=
  ∃ c d, Test j (afterTake s) a w c d ∧ a s ≤ min 1 (2*c) ∧ w s < min 1 (2*d)

def Answers (j : Bool) (s : Node) (a w : Node → ℝ) :=
  ∃ c d, Test j (afterTake s) a w c d ∧ Pass (-(2*c)) (-(a s)) (-(2*d)) (-(w s))

def Gate (j : Bool) (s : Node) (a w : Node → ℝ) :=
  if mayOffer s then
    if s.2.1 then Rolls j s a w ∧ Answers j s a w
    else Rolls j s a w ∨ Offers j s a w
  else Rolls j s a w

theorem roll_lt (h : Rolls j s a w) (ht : 0 < t) (le : t ≤ 1) :
    line t a w s < R j (line t a w) s := by
  obtain ⟨c,d,u,p,q⟩ := h
  exact (slope ht le p q).trans_le (roll u ht.le le)

theorem offer_lt (h : Offers j s a w) (ht : 0 < t) (le : t ≤ 1) :
    line t a w s < min 1 (2 * R j (line t a w) (afterTake s)) := by
  obtain ⟨c,d,u,p,q⟩ := h
  apply (security ht le p q).trans_le
  apply min_le_min le_rfl
  have z := roll u ht.le le
  unfold mix at z ⊢
  linarith

theorem answer_lt (h : Answers j s a w) (ht : 0 < t) (le : t ≤ 1) :
    line t a w s < max (-1) (2 * R j (line t a w) (afterTake s)) := by
  obtain ⟨c,d,u,p⟩ := h
  have k := cap p ht le
  have z := roll u ht.le le
  unfold line mix at k z ⊢
  rcases min_lt_iff.mp k with v|v
  · exact lt_max_of_lt_left (by linarith)
  exact lt_max_of_lt_right (by linarith)

theorem inside (h : Gate j s a w) (ht : 0 < t) (le : t ≤ 1) :
    line t a w s < F j (line t a w) s := by
  unfold Gate at h
  unfold F
  split
  · rw [if_pos (by assumption)] at h
    split
    · rw [if_pos (by assumption)] at h
      exact lt_min (roll_lt h.1 ht le) (answer_lt h.2 ht le)
    rw [if_neg (by assumption)] at h
    rcases h with l|r
    · exact lt_max_of_lt_left (roll_lt l ht le)
    exact lt_max_of_lt_right (offer_lt r ht le)
  rw [if_neg (by assumption)] at h
  exact roll_lt h ht le

/-- For example, set a=x outside a closed part, avoiding tests there.
Only the outer comparison must be justified separately. -/
theorem money {J : Node → Prop} (fixed : F j x = x) (gap : ∀ s, w s < a s) (cover : w ≤ x)
    (checked : ∀ s, J s → Gate j s a w) (outside : ∀ s, ¬ J s → a s ≤ x s) : a ≤ x := by
  apply compare (monotone j) fixed gap cover
  intro t ht le s bad
  exact inside (checked s (Classical.byContradiction fun z => (not_le_of_gt bad) (outside s z))) ht le

#print axioms money
end DoubleSix.Ray
