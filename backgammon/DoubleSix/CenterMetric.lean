import DoubleSix.CenterLift

/-! The projection to the ordinary centered right preserves both the
partial order and the entire sup distance of normalized solutions. -/
namespace DoubleSix.Center
open Arena Full Unlimited
noncomputable section

theorem exercise_gap (i p : Bool) (a b c d : ℝ) :
    |exercise i p a c - exercise i p b d| ≤ max |a-b| |c-d| := by
  by_cases e : p=i
  · simp only [exercise,if_pos e]
    split
    · exact abs_min_sub_min_le_max _ _ _ _
    exact abs_max_sub_max_le_max _ _ _ _
  simp only [exercise,if_neg e]
  exact le_max_left _ _

theorem option_stable (i : Bool) (z u : Table) {e : ℝ} (p : 0 ≤ e)
    (h : ∀ s, |z s-u s| ≤ e) (s : State) :
    |optionPrice i z s-optionPrice i u s| ≤ e := by
  have test (x : Table) (hx : ∀ t, |x t-optionPrice i u t| ≤ e) (t : State) :
      |T _ (optionGame i z) x t - optionPrice i u t| ≤ e := by
    rw [option_eval]
    have k := (exercise_gap i t.2.1 (wait false x t) (wait false (optionPrice i u) t)
      (z t) (u t)).trans (max_le (wait_gap false p hx t) (h t))
    rwa [option_eq] at k
  have a := enclose _ (optionGame i z) (fun t => optionPrice i u t-e)
    (fun t => optionPrice i u t+e)
    (fun t => by
      have l := test (fun v => optionPrice i u v-e) (fun v => by simp [abs_of_nonneg p]) t
      dsimp only
      linarith only [(abs_le.mp l).1])
    (fun t => by
      have l := test (fun v => optionPrice i u v+e) (fun v => by simp [abs_of_nonneg p]) t
      dsimp only
      linarith only [(abs_le.mp l).2])
  have x : optionPrice i u s-e ≤ optionPrice i z s := a.1 s
  have y : optionPrice i z s ≤ optionPrice i u s+e := a.2 s
  exact abs_le.mpr ⟨by linarith only [x],by linarith only [y]⟩

theorem expand_distance (z u : Table) : dist (expand z) (expand u) = dist z u := by
  have b : ∀ s, |z s-u s| ≤ dist z u := fun s => by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist z u s
  apply le_antisymm
  · apply (dist_pi_le_iff dist_nonneg).mpr
    rintro ⟨r,p,_|i⟩ <;> rw [Real.dist_eq]
    · exact b (r,p,())
    exact option_stable i _ _ dist_nonneg b (r,p,())
  apply (dist_pi_le_iff dist_nonneg).mpr
  rintro ⟨r,p,⟨⟩⟩
  exact dist_le_pi_dist (expand z) (expand u) (r,p,none)

theorem max_gap {x y : Node → ℝ} (hx : F false x=x) (hy : F false y=y) :
    dist x y = dist (sectionAt x none) (sectionAt y none) := by
  have eq := expand_distance (sectionAt x none) (sectionAt y none)
  rwa [recover hx,recover hy] at eq

theorem option_order (i : Bool) : Monotone (optionPrice i) := by
  intro x y h
  have a : optionPrice i x ≤ T _ (optionGame i y) (optionPrice i x) := by
    intro s
    rw [option_eval]
    apply (option_eq i x s).ge.trans
    unfold exercise
    split
    · split
      · exact min_le_min le_rfl (h s)
      exact max_le_max le_rfl (h s)
    exact le_rfl
  exact (enclose _ _ _ _ a (equation _ _).le).1

theorem expand_order : Monotone expand := by
  rintro x y h ⟨r,p,_|i⟩
  · exact h (r,p,())
  exact option_order i h (r,p,())

theorem price_order (j : Bool) : Monotone (price j) := by
  intro x y h
  have a : price j x ≤ T _ (before j y) (price j x) := by
    intro s
    rw [eval]
    apply (fixes j x s).ge.trans
    have w := mul_le_mul_of_nonneg_left (h s) (by norm_num : (0:ℝ) ≤ 2)
    unfold quote
    split
    · exact min_le_min le_rfl (max_le_max le_rfl w)
    exact max_le_max le_rfl (min_le_min le_rfl w)
  exact (enclose _ _ _ _ a (equation _ _).le).1

theorem reduced_order : Monotone solveCenter :=
  fun _ _ h => price_order false (fun s => expand_order h (owned s))

theorem reduced_distance (x y : Table) :
    dist (solveCenter x) (solveCenter y) ≤ 2*dist x y := by
  have p := mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (dist_nonneg (x:=x) (y:=y))
  apply (dist_pi_le_iff p).mpr
  intro s
  rw [Real.dist_eq]
  refine stable false _ _ p ?_ s
  intro t
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [← expand_distance,← Real.dist_eq]
  exact dist_le_pi_dist _ _ (owned t)

#print axioms max_gap
#print axioms expand_order
#print axioms reduced_distance
end
end DoubleSix.Center
