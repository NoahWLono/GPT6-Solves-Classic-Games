import DoubleSix.LoneGame

/-! If the rule is optimal for a payoff schedule, the actual
value must be the corresponding linear combination. This argument
only needs the policy evaluation rows, without inequalities. -/
namespace DoubleSix.Lone
noncomputable section
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena
open DoubleSix.Last (board pad)
open DoubleSix.Bear (rolls)

variable {x y : Nat} {a b : ℝ} {s : State Unit} {v : State Unit → ℝ}
  {r : Terms Unit} {d : Roll}

def target (s : State Unit) (d : Roll) :=
  pack 14 (choice (s.1.val.1.headD 0) (s.1.val.2.headD 0) d)

def rule (s : State Unit) (d : Roll) : Plays s d :=
  if h : target s d ∈ moves s.1.val d.1 d.2 then ⟨_,h⟩ else base s d

theorem follows (w : s.1.val = board 14 (x,y)) (ok : live x y) (f : d ∈ rolls) :
    rule s d = chosen w ok f := by
  have eq : target s d = (chosen w ok f).val := by
    simp only [target,chosen,w,board,pad,List.headD_cons]
  have h : target s d ∈ moves s.1.val d.1 d.2 := by rw [eq]; exact (chosen w ok f).property
  rw [rule,dif_pos h]
  exact Subtype.ext eq

def fixedGame (r : Terms Unit) : Game (layout Unit) := fun s =>
  .leaf (.inr (fun d => .leaf (next r s () d (rule s d))))

theorem forced (law : WinLaw r a b) (win : Optimal r) :
    Agrees a b (value _ (game r)) := by
  apply interior (fixedGame r)
  · rintro s ⟨x,y,ok,w⟩
    let v := value _ (game r)
    have eq : T _ (fixedGame r) v s = T _ (game r) v s := by
      rw [roll law]
      change (rolls.map fun d => pay _ v (next r s () d (rule s d))).sum / 36 = _
      have h : ∀ d ∈ rolls, pay _ v (next r s () d (rule s d)) =
          fold (pay _ v) (choices r s () d) := by
        intro d f
        rw [follows w ok f]
        exact (win w ok f).symm
      rw [List.map_congr_left h]
    exact eq.trans (congrFun (equation _ _) s)
  rintro u agree s ⟨x,y,ok,w⟩
  change (rolls.map fun d => pay _ u (next r s () d (rule s d))).sum / 36 = _
  simp only [vector,w,board,pad,List.headD_cons]
  apply average_of _ _ _ _ ok
  intro d f
  rw [follows w ok f]
  exact price law agree _ (show (chosen w ok f).val = pack 14 (choice x y d) from rfl)

theorem necessary (law : WinLaw r a b) (win : Optimal r)
    (ok : live x y) (f : d ∈ rolls) (u : Route)
    (m : pack 14 u ∈ moves (board 14 (x,y)) d.1 d.2) :
    reward a b u ≤ reward a b (choice x y d) := by
  let s : State Unit := (atBoard ok,false,())
  let v := value _ (game r)
  have w : s.1.val = board 14 (x,y) := rfl
  let t : Plays s d := ⟨_,m⟩
  have ag := forced law win
  have cmp := (all_actions r s () d (pay _ v)).2 t
  change pay _ (value _ (game r)) (next r s () d t) ≤ fold _ (choices r s () d) at cmp
  rw [win w ok f,price law ag _ (show t.val = pack 14 u from rfl),
    price law ag _ (show (chosen w ok f).val = pack 14 (choice x y d) from rfl)] at cmp
  simpa only [s,sign,Bool.false_eq_true,if_false,one_mul] using cmp

#print axioms forced
#print axioms necessary
end
end DoubleSix.Lone
