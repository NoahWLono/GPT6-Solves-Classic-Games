import DoubleSix.CornerPrices

namespace DoubleSix.Reduced.Corner
open DoubleSix.Cash
open Place
noncomputable section

variable {i : Bool} {x : Key → ℝ} (h : step turn i x = x)

theorem escape (a b c d : ℝ)
    (u : (3+d)/4 = a) (v : max ((3+c)/4) (min 1 (2*a)) = b)
    (w : (-3+b)/4 = c) (z : min ((-3+a)/4) (max (-1) (2*c)) = d) :
    1/2 ≤ a ∧ 1 ≤ b ∧ -1/2 ≤ c ∧ -1 ≤ d := by
  have dd : -1 ≤ d := by
    by_contra! e
    have e' := le_max_left (-1:ℝ) (2*c)
    rcases min_choice ((-3+a)/4) (max (-1) (2*c)) with eq|eq <;> linarith
  have aa : 1/2 ≤ a := by linarith
  have bb : 1 ≤ b := by
    rw [← v]
    exact le_max_of_le_right (le_min le_rfl (by linarith))
  exact ⟨aa,bb,by linarith,dd⟩

include h in
theorem safe_deuce :
    1/2 ≤ x (deuce,i,false) ∧ 1 ≤ x (deuce,i,true) ∧
    -1/2 ≤ x (deuce,!i,false) ∧ -1 ≤ x (deuce,!i,true) := by
  have u := unowned h deuce i
  have v := owned h deuce i
  have w := unowned h deuce (!i)
  have z := owned h deuce (!i)
  cases i <;> norm_num [price,best,signed] at u v w z <;>
    exact escape _ _ _ _ u v w z

include h in
theorem safe_ace (p b : Bool) : x (ace,p,b) = if p=i then 1 else -1 := by
  have u := unowned h ace p
  have v := owned h ace p
  rw [← u] at v
  cases b
  · rw [← u]
    cases p <;> cases i <;> norm_num [price,signed]
  rw [← v]
  cases p <;> cases i <;> norm_num [price,best,signed]

include h in
theorem punish (s : Place) (e : s=ace ∨ s=deuce) (b : Bool) : 1/2 ≤ x (s,i,b) := by
  rcases e with rfl|rfl
  · rw [safe_ace h,if_pos rfl];norm_num
  cases b
  · exact (safe_deuce h).1
  exact le_trans (by norm_num : (1:ℝ)/2 ≤ 1) (safe_deuce h).2.1

#print axioms safe_deuce
#print axioms punish
end
end DoubleSix.Reduced.Corner
