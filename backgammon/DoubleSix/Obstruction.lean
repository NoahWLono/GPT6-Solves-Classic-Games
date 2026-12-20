import DoubleSix.Dance

/-! A local obstruction to global uniqueness. This theorem does not assert
that the strict arithmetic condition holds at a particular position. -/
namespace DoubleSix.Dance
open DoubleSix.Unlimited DoubleSix.Full DoubleSix.Arena DoubleSix.Mirror
open DoubleSix.Executable (terms)

variable (j : Bool) (x : Node → ℝ) {b : Position}

def ours (b : Position) (p : Bool) : Node := (b,p,some p)
def theirs (b : Position) (p : Bool) : Node := (b,p,some (!p))

theorem arithmetic {a r v m n : ℝ} (em : 36*a = 11*m - 25*v)
    (en : 36*r = 11*n - 25*a) (ev : v = max r (min 1 (2*a))) (hm : m ≤ 3)
    (large : 86*n < 97*m) :
    v = 2*a ∧ v < 1 ∧ r < v := by
  have small : 2*a < 1 := by
    by_contra! h
    rw [min_eq_left h] at ev
    have w : 1 ≤ v := ev.symm ▸ le_max_right _ _
    linarith
  rw [min_eq_right small.le] at ev
  rcases lt_or_ge r (2*a) with l|l
  · rw [max_eq_right l.le] at ev
    exact ⟨ev,by linarith,by linarith⟩
  · rw [max_eq_left l] at ev
    linarith

theorem ceiling (h : x ≤ (fun _ => 3)) (s : Node) : R j x s ≤ 3 := by
  have bd := (Executable.initial_pair _ (unit_bound j) (by norm_num)).2
  norm_num at bd
  exact (mono _ (game (terms (unitRoll j))) h s).trans (bd s)

theorem exit_upper (h : Five b) (top : x ≤ (fun _ => 3)) (p : Bool) (c : Rights) :
    exit j x (b,p,c) ≤ 3 := by
  let z : Node → ℝ := fun _ => 3
  have t : 36 * R j z (b,p,c) = 11 * exit j z (b,p,c) + 25*3 := split_roll j h p c z
  exact le_trans (exit_mono j top _) (by linarith [ceiling j z le_rfl (b,p,c)])

theorem grows (h : Five b) (y : Node → ℝ) (le : x ≤ y) (p : Bool) :
    25 * (y (ours b (!p)) - x (ours b (!p))) ≤
    36 * (R j y (theirs b p) - R j x (theirs b p)) := by
  unfold ours theirs
  linarith [split_roll j h p (some (!p)) y, split_roll j h p (some (!p)) x,
    exit_mono j le (b,p,some (!p))]

theorem raises (h : Five b) (top : x ≤ (fun _ => 3)) (fixed : F j x = x)
    (symmetricValue : Mirror.reverse x = x) (strict : R j x (ours b false) < x (ours b false))
    (take : x (ours b false) = 2 * R j x (theirs b false))
    (small : x (ours b false) < 1) :
    ∃ y, y ≤ (fun _ => 3) ∧ y ≤ F j y ∧ ¬ y ≤ x := by
  classical
  let d := min (1-x (ours b false)) (x (ours b false) - R j x (ours b false))
  have pos : 0 < d := lt_min (by linarith) (by linarith)
  have one : d ≤ 1-x (ours b false) := min_le_left _ _
  have gap : d ≤ x (ours b false) - R j x (ours b false) := min_le_right _ _
  have opposite : -x (ours b true) = x (ours b false) :=
    congrFun symmetricValue (ours b false)
  have op (s : Node) : Mirror.reverse (R j x) s = R j x s := by
    rw [← Mirror.rolled,symmetricValue]
  have negate : -R j x (ours b true) = R j x (ours b false) := op (ours b false)
  have negated : -R j x (theirs b true) = R j x (theirs b false) := op (theirs b false)
  let y (s : Node) := if s = ours b false ∨ s = ours b true then x s + d else x s
  have higher : x ≤ y := by
    intro s
    dsimp only [y]
    split <;> linarith
  have up (p : Bool) : y (ours b p) = x (ours b p) + d := by cases p <;> simp [y]
  have held : y (ours b true) ≤ R j x (ours b true) := by
    rw [up]
    linarith
  have cap : y (ours b false) ≤ 1 := by
    rw [up]
    linarith
  have gain (p : Bool) :
      25*d ≤ 36 * (R j y (theirs b p) - R j x (theirs b p)) := by
    simpa only [up,add_sub_cancel_left] using grows j x h y higher p
  refine ⟨y,?_,?_,fun z => ?_⟩
  · intro s
    by_cases hi : s = ours b false ∨ s = ours b true
    · rcases hi with rfl|rfl
      · exact cap.trans (by norm_num)
      · exact held.trans (ceiling j x top _)
    · simpa only [y,if_neg hi] using top s
  · intro s
    by_cases hi : s = ours b false ∨ s = ours b true
    · rcases hi with rfl|rfl
      · change y (ours b false) ≤ max (R j y (ours b false)) (min 1 (2*R j y (theirs b false)))
        apply le_max_of_le_right
        refine le_min cap ?_
        rw [up]
        linarith [gain false]
      · change y (ours b true) ≤ min (R j y (ours b true)) (max (-1) (2*R j y (theirs b true)))
        refine le_min (held.trans (mono _ _ higher _)) (le_max_of_le_right ?_)
        rw [up]
        linarith [gain true]
    · have w := monotone j higher
      rw [fixed] at w
      simpa only [y,if_neg hi] using w s
  · have z0 := z (ours b false)
    rw [up] at z0
    linarith

theorem limit (h : Five b) (fixed : F j x = x) (unique : ∀ y, F j y = y → y = x) :
    97*exit j x (theirs b false) ≤ 86*exit j x (ours b false) := by
  have sym := symmetric j x fixed unique
  obtain ⟨top,upper⟩ := bound j x unique
  by_contra! greater
  have a : x (theirs b false) = R j x (theirs b false) :=
    (congrFun fixed (theirs b false)).symm
  have v : x (ours b false) = max (R j x (ours b false))
      (min 1 (2*R j x (theirs b false))) := (congrFun fixed (ours b false)).symm
  have opposite : -x (ours b true) = x (ours b false) := congrFun sym (ours b false)
  have negated : -x (theirs b true) = x (theirs b false) := congrFun sym (theirs b false)
  have m : 36*R j x (theirs b false) = 11*exit j x (theirs b false) - 25*x (ours b false) := by
    have u := split_roll j h false (some true) x
    change 36*R j x (theirs b false) = 11*exit j x (theirs b false) + 25*x (ours b true) at u
    linarith
  have n : 36*R j x (ours b false) = 11*exit j x (ours b false) - 25*R j x (theirs b false) := by
    have u := split_roll j h false (some false) x
    change 36*R j x (ours b false) = 11*exit j x (ours b false) + 25*x (theirs b true) at u
    linarith
  obtain ⟨take,small,strict⟩ := arithmetic m n v (exit_upper j x h top _ _) greater
  obtain ⟨y,t,u,no⟩ := raises j x h top fixed sym strict take small
  exact no (upper y t u)

#print axioms limit
end DoubleSix.Dance
