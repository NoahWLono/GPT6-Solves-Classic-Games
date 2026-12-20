import DoubleSix.CornerClip

/-! Lower bound on every real fixed point. -/
namespace DoubleSix.Reduced.Corner
open DoubleSix.Cash
open Place
noncomputable section
variable {i : Bool} {x : Key → ℝ} (h : step turn i x = x)

theorem lower_le (i : Bool) (x : Key → ℝ) (p b : Bool) :
    lower i x p b ≤ table i (barOne,p,b) := min_le_left _ _

theorem below_lower {p b : Bool} {u : ℝ}
    (cap : u ≤ table i (barOne,p,b))
    (each : ∀ s, (s=barOne ∨ s=barTwo) → u ≤ x (s,p,b)) :
    u ≤ lower i x p b :=
  le_min cap (le_min (each _ (.inl rfl)) (each _ (.inr rfl)))

include h in
theorem lower_bounds :
    1/28 ≤ lower i x i false ∧ 1/7 ≤ lower i x i true ∧
    -1/7 ≤ lower i x (!i) false ∧ -2/7 ≤ lower i x (!i) true := by
  have low := lower_le i x i true
  have neg := lower_le i x (!i) false
  have top := lower_le i x (!i) true
  have ne : (!i) ≠ i := by cases i <;> decide
  simp only [table,if_pos rfl,if_neg ne,Bool.false_eq_true,if_false,if_true] at low neg top
  apply simple
  · apply below_lower
    · simp only [table,if_pos rfl,Bool.false_eq_true,if_true,if_false]; linarith only [top]
    intro s e
    rw [← unowned h s i]
    exact own_roll i x false _ e
  · apply below_lower
    · simp only [table,if_pos rfl,Bool.false_eq_true,if_true,if_false]; linarith only [neg]
    intro s e
    rw [← owned h s i,best,if_pos rfl]
    exact le_max_of_le_left (own_roll i x true _ e)
  · apply below_lower
    · simp [table,ne]; linarith only [low]
    intro s e
    rw [← unowned h s (!i)]
    exact reply_roll h false _ e
  apply below_lower
  · apply min_le_of_right_le
    rw [table,if_neg ne,if_pos rfl]
    exact max_le (by norm_num) (by linarith only [neg])
  intro s e
  have u : lower i x (!i) false ≤ x (s,!i,false) := by
    rcases e with rfl|rfl
    · exact (below _ _ _ _).1
    exact (below _ _ _ _).2
  have op : signed i (signed (!i) 1) = -1 := by cases i <;> simp [signed]
  rw [← owned h s (!i),best,if_neg ne,Bool.not_not,best,if_pos rfl,op]
  exact min_le_min (reply_roll h true _ e) (max_le_max le_rfl
    (mul_le_mul_of_nonneg_left u (by norm_num)))

include h in
theorem bar_lower (s : Place) (e : s=barOne ∨ s=barTwo) (p b : Bool) :
    table i (s,p,b) ≤ x (s,p,b) := by
  have le : lower i x p b ≤ x (s,p,b) := by
    rcases e with rfl|rfl
    · exact (below _ _ _ _).1
    exact (below _ _ _ _).2
  have q := lower_bounds h
  refine le_trans ?_ le
  have neq : (!i) ≠ i := by cases i <;> decide
  rcases e with rfl|rfl <;> cases b <;> by_cases ip : p=i
  all_goals first
    | rw [ip]; simp only [table,if_pos rfl,Bool.false_eq_true,if_false]
    | rw [show p = !i from by cases p <;> cases i <;> simp_all]
      simp only [table,if_neg neq,Bool.false_eq_true,if_false,if_pos rfl]
  all_goals first | exact q.1 | exact q.2.1 | exact q.2.2.1 | exact q.2.2.2

#print axioms lower_bounds
#print axioms bar_lower
end
end DoubleSix.Reduced.Corner
