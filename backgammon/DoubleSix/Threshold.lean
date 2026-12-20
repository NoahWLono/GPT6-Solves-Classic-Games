import DoubleSix.Obstruction
import DoubleSix.Premium

/-! Combine the global ownership bound with the double-dance test.
All tests below are on the actual one-turn evaluator, for either choice
of Jacoby. No numerical estimates are assumed by the theorem. -/
namespace DoubleSix.Dance
open DoubleSix.Unlimited DoubleSix.Rules DoubleSix.Full DoubleSix.Arena
open DoubleSix.Bear (rolls mass sum_mono)
open DoubleSix.Executable (terms)
variable (j : Bool) {x : Node → ℝ} (fx : F j x = x)
include fx

theorem advance (b : Position) (d : Roll) :
    5*eval j x (ours b false) d ≤ 4*eval j x (theirs b false) d + 3 := by
  let r := terms (unitRoll j)
  let s := ours b false
  let t := theirs b false
  obtain ⟨⟨m,eq⟩,_⟩ := all_actions r s s.2.2 d (pay _ x)
  have opt : pay _ x (next r t t.2.2 d m) ≤ eval j x t d :=
    (all_actions r t t.2.2 d (pay _ x)).2 m
  have h : 5*pay _ x (next r s s.2.2 d m) ≤ 4*pay _ x (next r t t.2.2 d m) + 3 := by
    by_cases w : finished m.val.2.swap
    · simp only [next,w,dif_pos,pay,Sum.elim_inl,id]
      have a : r.win s.2.1 s.2.2 m.val.2.2 ≤ 3 := by
        have q := ((unit_bound j).2 false (some false) m.val.2.2).2
        change ((unitRoll j).win false (some false) m.val.2.2 : ℝ) ≤ _
        exact_mod_cast q
      have e : r.win s.2.1 s.2.2 m.val.2.2 = r.win t.2.1 t.2.2 m.val.2.2 := by
        simp [r,s,t,ours,theirs,terms,unitRoll,Cube.factor]
      linarith
    · simp only [next,dif_neg w,pay,Sum.elim_inr]
      let v : Position := ⟨m.val.2.swap,valid_swap (turn_valid b.property.1 m.property),
        turn_unlocked m.property b.property.2.1,w⟩
      exact (Premium.hull j fx (v,true,none)).2.2.1
  change 5*eval j x s d ≤ 4*eval j x t d + 3
  have e : eval j x s d = pay _ x (next r s s.2.2 d m) := eq
  linarith

theorem mean (b : Position) :
    5*exit j x (ours b false) ≤ 4*exit j x (theirs b false) + 3 := by
  let g (s : Node) (r : Roll) := if fired b r then eval j x s r else 0
  have sum (l : List Roll) :
      5*(l.map (g (ours b false))).sum ≤
        4*(l.map (g (theirs b false))).sum + 3*((l.length:ℝ)-waitCount b l) := by
    induction l with
    | nil => simp [waitCount]
    | cons d l ih =>
      have t := advance j fx b d
      cases e : fired b d <;>
        simp only [List.map_cons,List.sum_cons,List.length_cons,g,e,if_true,if_false,
          Bool.false_eq_true,waitCount,Nat.cast_add,Nat.cast_one,Nat.cast_zero] at ih ⊢ <;>
        linarith
  have z := sum rolls
  rw [mass.1,waits] at z
  push_cast at z
  change 5*((rolls.map (g (ours b false))).sum/11) ≤
    4*((rolls.map (g (theirs b false))).sum/11)+3
  linarith

theorem thresholds (b : Position) (board : Five b) (unique : ∀ y, F j y = y → y = x) :
    exit j x (theirs b false) ≤ 86/47 ∧ exit j x (ours b false) ≤ 97/47 := by
  have a := mean j fx b
  have c := limit j x board fx unique
  constructor <;> linarith

#print axioms thresholds
end DoubleSix.Dance
