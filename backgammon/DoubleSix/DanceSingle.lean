import DoubleSix.DanceBox
import DoubleSix.Dead

/-! A borne-off checker caps every normalized fixed price for the
opponent. This includes the centered Jacoby operator. -/
namespace DoubleSix.Dance
open Unlimited Full Arena Rules
open Executable (terms)
noncomputable section

def single (s : Node) := Dead.single s.2.1 s.1.val
instance (s : Node) : Decidable (single s) := by unfold single Dead.single; infer_instance

def ceilingAt (x : Node → ℝ) (s : Node) := if single s then (1:ℝ) else x s

theorem one_roll (j : Bool) (x : Node → ℝ) {s : Node} (h : single s) :
    R j (ceilingAt x) s ≤ 1 := by
  let r := terms (unitRoll j)
  let y := ceilingAt x
  let z (d : Roll) := fold (pay _ y) (choices r s s.2.2 d)
  have per (d : Roll) : z d ≤ 1 := by
    obtain ⟨a,eq⟩ := (all_actions r s s.2.2 d (pay _ y)).1
    have q := Dead.turn (p:=s.2.1) (b:=s.1.val) h a.property
    refine eq.le.trans ?_
    by_cases e : finished a.val.2.swap
    · simp only [next,e,dif_pos,pay,Sum.elim_inl,id]
      have w : ∀ p b, Dead.single p b → r.win p s.2.2 b.2 ≤ 1 := by
        intro p b hp
        cases p
        · change 0 ∈ b.2 at hp
          simp [r,terms,unitRoll,Cube.factor,hp]
        · simp [r,terms,unitRoll,Cube.factor]
          split_ifs <;> norm_num
      exact w _ _ q.1
    · simp only [next,dif_neg e,pay,Sum.elim_inr]
      apply le_of_eq
      apply if_pos
      exact q.2
  have q := Bear.sum_mono Bear.rolls z (fun _ => (1:ℝ)) (fun d _ => per d)
  have m : (Bear.rolls.map (fun _ => (1:ℝ))).sum = 36 := by
    rw [List.map_const',List.sum_replicate,Bear.mass.1,nsmul_eq_mul]
    norm_num
  change (Bear.rolls.map z).sum /36 ≤ 1
  linarith only [q,m]

theorem post_single {j : Bool} {x : Node → ℝ} (hx : x ≤ F j x) : x ≤ ceilingAt x := by
  let y := ceilingAt x
  let cut : Game (layout Rights) := fun s =>
    if y s < x s then game (terms (unitRoll j)) s else .leaf (.inl (x s))
  have low : x ≤ T _ cut x := by
    intro s
    by_cases w : y s < x s
    · have a : 1 < x s := by
        unfold y ceilingAt at w
        split at w
        · exact w
        exact (lt_irrefl _ w).elim
      have u := hx s
      simp only [T,cut,if_pos w]
      change x s ≤ R j x s
      rw [F] at u
      split at u
      · split at u
        · exact u.trans (min_le_left _ _)
        exact (le_max_iff.mp u).resolve_right fun g => not_le.mpr a (g.trans (min_le_left _ _))
      exact u
    · simp [T,cut,w,fold,post]
  have high : T _ cut y ≤ y := by
    intro s
    by_cases w : y s < x s
    · have a : single s := by
        unfold y ceilingAt at w
        split at w
        · assumption
        exact (lt_irrefl _ w).elim
      simp only [T,cut,if_pos w]
      exact (one_roll j x a).trans_eq (if_pos a : ceilingAt x s = 1).symm
    · simp [T,cut,w,fold,post]
      exact not_lt.mp w
  exact (enclose _ cut x y low high).1.trans (enclose _ cut x y low high).2

theorem singles_exit {j : Bool} (v : Cash.Board.Solution j) {b : Position} (f : Five b)
    (off : 0 ∈ b.val.2) : mPlus v b ≤ 1 := by
  let y := ceilingAt v.high
  have m : mPlus v b ≤ exit j y (theirs b false) :=
    exit_mono j (post_single (show F j v.high=v.high from v.greatest.1).ge) _
  have r : R j y (theirs b false) ≤ 1 := one_roll _ _ off
  have q : y (ours b true) = 1 :=
    if_pos (show 0 ∈ b.val.1 from
      (show b.val.2=b.val.1 from congrArg Prod.fst f.equal) ▸ off)
  have d : 36 * R j y (theirs b false) =
      11*exit j y (theirs b false) + 25*y (ours b true) := split_roll j f false (some true) _
  linarith only [d,q,r,m]

#print axioms post_single
#print axioms singles_exit
end
end DoubleSix.Dance
