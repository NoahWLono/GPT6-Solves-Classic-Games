import DoubleSix.Input
namespace DoubleSix.Money
open Rules

def play (b : Board) (tr : Path) :=
  tr.foldl (fun pos m => applyStep pos m.1 m.2) b

def run (b : Board) : List ((Nat × Nat) × Path) → Option Board
  | [] => some b
  | ((d,e),tr)::tl =>
    let z := play b tr
    if decide (1 ≤ d ∧ d ≤ 6 ∧ 1 ≤ e ∧ e ≤ 6) && (moves b d e).contains (tr,z)
    then run z.swap tl
    else none

inductive Reach : Board → Board → Prop
  | refl (b) : Reach b b
  | step {b d e tr z w} : (1 ≤ d ∧ d ≤ 6 ∧ 1 ≤ e ∧ e ≤ 6) →
      (tr,z) ∈ moves b d e → Reach z.swap w → Reach b w

theorem run_sound {b z : Board} {l} (h : run b l = some z) : Reach b z := by
  induction l generalizing b with
  | nil => simp [run] at h; subst z; exact .refl _
  | cons item l ih =>
    rcases item with ⟨⟨d,e⟩,tr⟩
    simp only [run] at h
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem] at hs
      exact .step hs.1 hs.2 (ih h)
    · contradiction

def witness : Board := (playAfter (start,start) prefixRolls)
where
  playAfter (b : Board) : List ((Nat × Nat) × Path) → Board
  | [] => b
  | (_,tr)::tl => playAfter (play b tr).swap tl

set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

theorem opening : prefixRolls.head? = some ((3,2),[(3,8),(2,24)]) := by decide +kernel

theorem reaches : Reach (start,start) witness := by
  apply run_sound (l := prefixRolls)
  decide +kernel

def dance (b : Board) (r : Nat × Nat) :=
  (moves b r.1 r.2).contains ([],b)

def dice := [1,2,3,4,5,6]
def count (b : Board) :=
  ((dice.flatMap fun d => dice.map (d,·)).filter (dance b)).length

theorem first : count witness = 25 := by decide +kernel
theorem second : count witness.swap = 16 := by decide +kernel

#print axioms reaches
#print axioms first
#print axioms second
end DoubleSix.Money
