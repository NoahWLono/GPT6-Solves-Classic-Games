import DoubleSix.CornerRace
import DoubleSix.CornerFixed

/-! Compare bar positions to the quarter-win system, clipping each
minimum of the two board prices at its proposed lower endpoint. -/
namespace DoubleSix.Reduced.Corner
open DoubleSix.Cash
open Place
noncomputable section

def lower (i : Bool) (x : Key → ℝ) (p b : Bool) :=
  min (table i (barOne,p,b)) (min (x (barOne,p,b)) (x (barTwo,p,b)))

variable {i : Bool} {x : Key → ℝ} (h : step turn i x = x)

theorem below (i : Bool) (x : Key → ℝ) (p b : Bool) :
    lower i x p b ≤ x (barOne,p,b) ∧ lower i x p b ≤ x (barTwo,p,b) :=
  le_min_iff.mp (min_le_right _ _)

theorem own_cut (i : Bool) (x : Key → ℝ) (b : Bool) :
    lower i x i b ≤ 1/2 := by
  apply (min_le_left _ _).trans
  cases b <;> norm_num [table]

theorem own_roll (i : Bool) (x : Key → ℝ) (b : Bool) (s : Place)
    (e : s=barOne ∨ s=barTwo) :
    (1+3*lower i x (!i) (!b))/4 ≤ price i x i b s := by
  have a := (below i x (!i) (!b)).1
  have t (z : Place) : lower i x (!i) (!b) ≤
      best i i (x (barTwo,!i,!b)) (x (z,!i,!b)) :=
    by rw [best,if_pos rfl]; exact le_max_of_le_left (below i x (!i) (!b)).2
  have one : signed i (signed i 1) = 1 := by cases i <;> simp [signed]
  rcases e with rfl|rfl <;> rw [price,edge,one]
  · linarith only [a,t ace]
  linarith only [a,t deuce]

include h in
theorem reply_roll (b : Bool) (s : Place) (e : s=barOne ∨ s=barTwo) :
    (-1+3*lower i x i (!b))/4 ≤ price i x (!i) b s := by
  have a := (below i x i (!b)).1
  have t (z : Place) (hz : z=ace ∨ z=deuce) : lower i x i (!b) ≤
      best i (!i) (x (barTwo,i,!b)) (x (z,i,!b)) := by
    rw [best,if_neg (by cases i <;> decide)]
    exact le_min (below i x i (!b)).2 ((own_cut _ _ _).trans (punish h z hz _))
  have one : signed i (signed (!i) 1) = -1 := by cases i <;> simp [signed]
  rcases e with rfl|rfl <;> rw [price,edge,one,Bool.not_not]
  · linarith only [a,t ace (.inl rfl)]
  linarith only [a,t deuce (.inr rfl)]

theorem simple (a b c d : ℝ) (u : (1+3*d)/4 ≤ a) (v : (1+3*c)/4 ≤ b)
    (w : (-1+3*b)/4 ≤ c) (z : min ((-1+3*a)/4) (max (-1) (2*c)) ≤ d) :
    1/28 ≤ a ∧ 1/7 ≤ b ∧ -1/7 ≤ c ∧ -2/7 ≤ d := by
  have bb : 1/7 ≤ b := by linarith only [v,w]
  have cc : -1/7 ≤ c := by linarith only [w,bb]
  have dd : -2/7 ≤ d := by
    rcases min_le_iff.mp z with p|p
    · linarith only [p,u]
    linarith only [(le_max_right _ _).trans p,cc]
  exact ⟨by linarith only [u,dd],bb,cc,dd⟩

#print axioms reply_roll
#print axioms simple
end
end DoubleSix.Reduced.Corner
