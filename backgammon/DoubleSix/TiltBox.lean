import DoubleSix.TiltUnit

/-! An invariant box and the upper fixed point for normalized
ordinary money with extra weight on losses. -/
namespace DoubleSix.Tilt
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena DoubleSix.Unlimited
open DoubleSix.Bear (rolls mass sum_mono)
open Filter Topology Function

variable {r : ℝ} {x : Vector}

def boxed (x : Vector) : Prop := ∀ s, -6 ≤ x s ∧ x s ≤ 6

theorem action_box (lo : 1 ≤ r) (hi : r ≤ 2) (within : boxed x) (s : Node) (d : Roll) :
    -6 ≤ action r x s d ∧ action r x s d ≤ 6 := by
  obtain ⟨t,eq⟩ := (all_actions basic s s.2.2 d (cash r x)).1
  rw [action,eq]
  by_cases over : finished t.val.2.swap
  · rw [terminal_cash r x s d t over]
    let f := Cube.factor t.val.2.2 false Cube.center
    have a : (1:ℝ) ≤ f := by exact_mod_cast (Contest.terminal t.val.2.2).1
    have b : (f:ℝ) ≤ 3 := by exact_mod_cast (Contest.terminal t.val.2.2).2
    change -6 ≤ reward r s.2.1 f ∧ reward r s.2.1 f ≤ 6
    have low := mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg f)
    have high := mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg f)
    unfold reward
    split <;> constructor <;> linarith
  simp only [cash,next,dif_neg over,Sum.elim_inr]
  exact within _

theorem roll_box (lo : 1 ≤ r) (hi : r ≤ 2) (within : boxed x) :
    boxed (rolled r x) := by
  have const (z : ℝ) : (rolls.map fun _ => z).sum = 36 * z := by
    have same (l : List Roll) : (l.map fun _ => z).sum = l.length * z := by
      induction l with
      | nil => simp
      | cons i l ih =>
        simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ,ih]
        ring
    rw [same,mass.1]
    norm_num
  intro s
  have a := sum_mono rolls (fun _ => (-6:ℝ)) (action r x s)
    (fun d _ => (action_box lo hi within s d).1)
  have b := sum_mono rolls (action r x s) (fun _ => (6:ℝ))
    (fun d _ => (action_box lo hi within s d).2)
  rw [const] at a b
  unfold rolled
  constructor <;> linarith only [a,b]

theorem update_box (lo : 1 ≤ r) (hi : r ≤ 2) (within : boxed x) :
    boxed (update r x) := by
  intro s
  obtain ⟨a,b⟩ := roll_box lo hi within s
  unfold update
  split
  · split
    · exact ⟨le_min a (le_max_of_le_left (by linarith)),min_le_of_left_le b⟩
    exact ⟨le_max_of_le_left a,max_le b (min_le_of_left_le (by norm_num))⟩
  exact ⟨a,b⟩

abbrev high : Vector := fun _ => 6
abbrev low : Vector := fun _ => -6

theorem extremes (lo : 1 ≤ r) (hi : r ≤ 2) :
    ∃ b, boxed b ∧ update r b = b ∧ Tendsto (fun n => (update r)^[n] high) atTop (𝓝 b) := by
  have l : low ≤ update r low :=
    fun s => (update_box lo hi (x:=low) (by intro; norm_num [low]) s).1
  have u : update r high ≤ high :=
    fun s => (update_box lo hi (x:=high) (by intro; norm_num [high]) s).2
  obtain ⟨a,b,h⟩ := Extrema.bounds _ _ _ (update_mono r) (continuous_update r)
    (by intro; norm_num [low,high]) l u
  exact ⟨b,fun s => ⟨h.ordered.1.trans h.ordered.2.1 s,h.ordered.2.2 s⟩,h.highEq,h.upper⟩

#print axioms extremes
end DoubleSix.Tilt
