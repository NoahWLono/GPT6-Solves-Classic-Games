import DoubleSix.CenterOwned

/-! On an ordinary cube the owner can be priced as if allowed to
settle for the centered price whenever entitled to offer. This is a
valuation identity. The actual protocol still uses double and reply. -/
namespace DoubleSix.Center
open Arena Full Unlimited
noncomputable section

def reward (y : Table) (s : State) := spot s.2.1 (y s)
theorem sandwich (y : Table) :
    price false y ≤ optionPrice false (reward y) ∧
    optionPrice true (reward y) ≤ price false y := by
  let z := price false y
  have low : z ≤ T _ (optionGame false (reward y)) z := by
    intro s
    rw [option_eval]
    have h : quote s.2.1 (wait false z s) (y s) = z s := fixes _ _ _
    unfold reward
    cases e : s.2.1
    · rw [e] at h
      exact h.ge
    rw [e] at h
    exact h.ge.trans (min_le_left _ _)
  have high : T _ (optionGame true (reward y)) z ≤ z := by
    intro s
    rw [option_eval]
    have h : quote s.2.1 (wait false z s) (y s) = z s := fixes _ _ _
    unfold reward
    cases e : s.2.1
    · rw [e] at h
      exact (le_max_left _ _).trans h.le
    rw [e] at h
    exact h.le
  exact ⟨(enclose _ _ _ _ low (equation _ _).le).1,
    (enclose _ _ _ _ (equation _ _).ge high).2⟩

theorem settle (i : Bool) (y : Table) :
    optionPrice i (reward y) = optionPrice i (price false y) := by
  let x := optionPrice i (reward y)
  let z := price false y
  have h : T _ (optionGame i z) x = x := by
    funext s
    rw [option_eval]
    have b : exercise i s.2.1 (wait false x s) (reward y s) = x s :=
      option_eq _ _ _
    have o : quote s.2.1 (wait false z s) (y s) = z s := fixes _ _ _
    by_cases c : s.2.1=i
    · rw [exercise,if_pos c] at b ⊢
      unfold reward at b
      cases j : s.2.1
      · rw [j] at b o
        have hi : z s ≤ x s := by
          have e : i=false := c.symm.trans j
          unfold x; rw [e]; exact (sandwich y).1 s
        change max _ (z s) = x s
        change max (wait false x s) (spot false (y s)) = x s at b
        have l : spot false (y s) ≤ z s := (le_max_right _ _).trans o.le
        exact le_antisymm (max_le ((le_max_left _ _).trans b.le) hi)
          (b.ge.trans (max_le_max le_rfl l))
      rw [j] at b o
      have lo : x s ≤ z s := by
        have e : i=true := c.symm.trans j
        unfold x; rw [e]; exact (sandwich y).2 s
      change min _ (z s) = x s
      change min (wait false x s) (spot true (y s)) = x s at b
      have l : z s ≤ spot true (y s) := o.ge.trans (min_le_right _ _)
      exact le_antisymm ((min_le_min le_rfl l).trans b.le)
        (le_min (b.ge.trans (min_le_left _ _)) lo)
    rw [exercise,if_neg c] at b ⊢
    exact b
  exact (Arena.unique _ _).unique h (equation _ _)

def expand (z : Table) (s : Node) :=
  match s.2.2 with
  | none => z (s.1,s.2.1,())
  | some i => optionPrice i z (s.1,s.2.1,())

theorem restrict_expand (z : Table) : sectionAt (expand z) none = z := by
  funext s
  rcases s with ⟨b,p,⟨⟩⟩
  rfl

theorem recover {x : Node → ℝ} (h : F false x = x) :
    expand (sectionAt x none) = x := by
  funext s
  rcases s with ⟨b,p,_|i⟩
  · rfl
  change optionPrice i (sectionAt x none) (b,p,()) = sectionAt x (some i) (b,p,())
  rw [first_price h,← settle,owns h]
  rfl

#print axioms settle
#print axioms recover
end
end DoubleSix.Center
