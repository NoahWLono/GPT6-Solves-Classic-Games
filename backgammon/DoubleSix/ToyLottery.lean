import DoubleSix.ToyOffers

/-! One visit to T. The uncertainty inherited from a timeout in
the current game is reduced by a factor at most 7/8. The separate
continuation error e for future games is unchanged. -/
namespace DoubleSix.Toy
open DoubleSix.Stakes.Split Seat
noncomputable section

def cost (e x : ℝ) := e+7/8*x

variable {r e x t a b u v : ℝ} {N n m s : ℕ} {P : Award} {X : Grid}

theorem mix_le (lo : 1/8 ≤ t) (hi : t ≤ 1) (z : 0 ≤ x)
    (l : a ≤ u+e) (d : b ≤ v+(e+x)) :
    mix t a b ≤ mix t u v + cost e x := by
  have tp : 0 ≤ t := by linarith only [lo]
  unfold mix cost
  linarith only [mul_le_mul_of_nonneg_left l tp,
    mul_le_mul_of_nonneg_left d (sub_nonneg.mpr hi),
    mul_le_mul_of_nonneg_right lo z]

theorem mix_zero (lo : 1/8 ≤ t) (hi : t ≤ 1) (z : 0 ≤ x)
    (l : 0 ≤ u+e) (d : 0 ≤ v+(e+x)) :
    0 ≤ mix t u v + cost e x := by
  simpa [mix] using mix_le lo hi z l d

theorem mix_goal (lo : 1/8 ≤ t) (hi : t ≤ 1) (z : 0 ≤ x)
    (l : 32*(N:ℝ) ≤ u+e) (d : 0 ≤ v+(e+x)) :
    4*(N:ℝ) ≤ mix t u v + cost e x := by
  refine le_trans ?_ (mix_le lo hi z l d)
  unfold mix
  linarith only [mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg N : (0:ℝ) ≤ N)]

theorem mix_lift (z : 0 ≤ x) (l : a ≤ u+e) : a ≤ u+(e+x) := by linarith only [z,l]

theorem Valid.triple (v : Valid N s) : 0 < 3*s ∧ 3*s ≤ 6*N := by
  unfold Valid at v; omega

theorem Odds.p_le (d : Odds r) : p r ≤ 1 := by linarith only [d.reverse]

theorem choose_floor (g : Game r N n m) (z : 0 ≤ x) (pay : Prizes r N n m P e)
    (after : Supports r N n m (D r) X (e+x)) (hs : Valid N s) (q : Seat) :
    0 ≤ choose r n P X s q + cost e x := by
  have d := odds g.toLow
  have simple b := pay.floor b s hs.1 hs.regular
  have three b := pay.floor b _ hs.triple.1 hs.triple.2
  have risky b := mix_zero d.triple d.stop z (three b) (after.floor _ hs q.flip)
  rw [choose]
  split
  · exact min_credit (mix_zero d.simple d.p_le z (simple true)
      (mix_lift z (simple false))) (risky false)
  split
  · exact risky true
  exact mix_zero d.simple d.p_le z (simple false) (mix_lift z (simple true))

theorem choose_goal (g : Game r N n m) (z : 0 ≤ x) (pay : Prizes r N n m P e)
    (after : Supports r N n m (D r) X (e+x)) (hs : Valid N s) (close : n ≤ s) (q : Seat) :
    4*(N:ℝ) ≤ choose r n P X s q + cost e x := by
  have d := odds g.toLow
  have won := pay.goal s hs.1 hs.regular close
  have lost := mix_lift z (pay.floor true s hs.1 hs.regular)
  rw [choose]
  split
  · have swap (a b : ℝ) : mix (p r) a b = mix (1-p r) b a := by unfold mix; ring
    rw [swap]
    exact min_credit (mix_goal d.reverse (by linarith only [d.simple]) z won lost)
      (mix_goal d.triple d.stop z (pay.goal _ hs.triple.1 hs.triple.2 (by omega))
        (after.floor _ hs q.flip))
  rw [if_neg (fun w => (not_lt_of_ge close) w.2)]
  exact mix_goal d.simple d.p_le z won lost

#print axioms choose_goal
end
end DoubleSix.Toy
