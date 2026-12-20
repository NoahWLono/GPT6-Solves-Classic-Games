import DoubleSix.DanceBand

namespace DoubleSix.Dance
open Unlimited Full
noncomputable section
variable {j : Bool} (v : Cash.Board.Solution j) {b : Position} (f : Five b)
variable {l h : ℝ} (u : Feasible (mPlus v b) (nMinus v b) l h)

include f u in
theorem support : raiseBand v b l h ≤ F j (raiseBand v b l h) := by
  let y := raiseBand v b l h
  have up : v.high ≤ y := higher _ _ _ _
  have fx : F j v.high = v.high := v.greatest.1
  have base : v.high ≤ F j y := fx.ge.trans (monotone j up)
  obtain ⟨hh,hl,ha⟩ := shifted v b l h
  have one : 36*R j y (theirs b false) =
      11*exit j y (theirs b false)+25*y (ours b true) := split_roll j f false (some true) _
  have two : 36*R j y (theirs b true) =
      11*exit j y (theirs b true)+25*y (ours b false) := split_roll j f true (some false) _
  have three : 36*R j y (ours b true) =
      11*exit j y (ours b true)+25*y (theirs b false) := split_roll j f true (some true) _
  have m : mPlus v b ≤ exit j y (theirs b false) := exit_mono j up _
  have m' : -mPlus v b ≤ exit j y (theirs b true) :=
    (m_bounds v f).2.2.trans (exit_mono j up _)
  have n : -nMinus v b ≤ exit j y (ours b true) := by
    rw [n_eq v f,neg_neg];exact exit_mono j up _
  change h ≤ y _ at hh
  change -l ≤ y _ at hl
  change h/2 ≤ y _ at ha
  have a : h/2 ≤ R j y (theirs b false) := by linarith only [m,one,hl,u.raised]
  have d : -l ≤ 2*R j y (theirs b true) := by linarith only [m',two,hh,u.raised,u.order]
  have g : -l ≤ R j y (ours b true) := by linarith only [n,three,ha,u.wait]
  intro s
  change raiseBand v b l h s ≤ F j y s
  rw [raiseBand]
  split
  next e =>
    subst s
    apply max_le (base _)
    change h ≤ max (R j y (ours b false)) (min 1 (2*R j y (theirs b false)))
    exact le_max_of_le_right (le_min u.cap (by linarith only [a]))
  split
  next e =>
    subst s
    apply max_le (base _)
    change -l ≤ min (R j y (ours b true)) (max (-1) (2*R j y (theirs b true)))
    exact le_min g (le_max_of_le_right d)
  split
  next e =>
    subst s
    exact max_le (base _) a
  exact base _

include f u in
theorem encloses :
    h ≤ v.high (ours b false) ∧ v.low (ours b false) ≤ l ∧ h/2 ≤ v.high (theirs b false) := by
  have lift := topmost v _ (headroom _ _ _ _ u.cap u.floor) (support v f u)
  obtain ⟨p,q,r⟩ := shifted v b l h
  refine ⟨p.trans (lift _),?_,r.trans (lift _)⟩
  rw [← names v]
  change -v.high (ours b true) ≤ l
  exact neg_le.mp (q.trans (lift _))

#print axioms support
#print axioms encloses
end
end DoubleSix.Dance
