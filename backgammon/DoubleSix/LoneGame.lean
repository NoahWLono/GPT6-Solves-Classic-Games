import DoubleSix.LoneArena

/-! Interior Bellman identities identify the true values on a
closed set of positions. Stop immediately with the actual value
outside that set and invoke the full arena uniqueness theorem. -/
namespace DoubleSix.Lone
noncomputable section
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena
open DoubleSix.Last (board pad)
open DoubleSix.Bear (rolls)

variable {x y : Nat} {a b : ℝ} {s : State Unit} {v : State Unit → ℝ}
  {r : Terms Unit} {d : Roll}

def Fits (chart v : State Unit → ℝ) := ∀ s, inside s → v s = chart s

theorem identify (chart : State Unit → ℝ) (g : Game (layout Unit)) (v : State Unit → ℝ)
    (eqv : ∀ s, inside s → T _ g v s = v s)
    (eqw : ∀ u, Fits chart u → ∀ s, inside s → T _ g u s = chart s) :
    Fits chart v := by
  classical
  let g' : Game (layout Unit) := fun s => if inside s then g s else .leaf (.inl (v s))
  let w : State Unit → ℝ := fun s => if inside s then chart s else v s
  have agree : Fits chart w := fun s h => if_pos h
  have ev : T _ g' v = v := by
    funext s
    by_cases e : inside s
    · simpa only [T,g',if_pos e] using eqv s e
    simp only [T,g',if_neg e,fold,post,Sum.elim_inl,id]
  have ew : T _ g' w = w := by
    funext s
    by_cases e : inside s
    · have q := eqw w agree s e
      change fold _ (g' s) = if inside s then chart s else v s
      rw [if_pos e]
      exact (show g' s = g s from if_pos e) ▸ q
    simp only [T,g',if_neg e,fold,post,Sum.elim_inl,id,w]
  have same := (Arena.unique _ g').unique ev ew
  rw [same]
  exact agree

theorem interior (g : Game (layout Unit)) (v : State Unit → ℝ)
    (eqv : ∀ s, inside s → T _ g v s = v s)
    (eqw : ∀ u, Agrees a b u → ∀ s, inside s → T _ g u s = vector a b s) :
    Agrees a b v := by
  exact identify (vector a b) g v eqv eqw

theorem average_of (f : Roll → ℝ) (sgn a b : ℝ) (ok : live x y)
    (h : ∀ d ∈ rolls, f d = sgn * reward a b (choice x y d)) :
    (rolls.map f).sum / 36 = sgn * equity a b x y := by
  rw [List.map_congr_left h]
  exact average _ _ _ ok

theorem roll (law : WinLaw r a b) (s : State Unit) (u : State Unit → ℝ) :
    T _ (game r) u s =
    (rolls.map fun d => fold (pay _ u) (choices r s () d)).sum / 36 := by
  have none : r.canOffer s.2.1 s.2.2 = false := law.1 _
  simp only [T,game,none,Bool.false_eq_true,if_false,fold,post,Sum.elim_inr]

theorem true_values (law : WinLaw r a b) (cone : Cone a b) :
    Agrees a b (value _ (game r)) := by
  apply interior (game r) _ (fun s _ => congrFun (equation _ _) s)
  rintro u agree s ⟨x,y,ok,w⟩
  rw [roll law]
  simp only [vector,w,board,pad,List.headD_cons]
  exact average_of _ _ _ _ ok (fun _ h => branch law cone agree w ok h)

def Optimal (r : Terms Unit) :=
  ∀ {s : State Unit} {x y : Nat} {d : Roll}
    (w : s.1.val = board 14 (x,y)) (ok : live x y) (f : d ∈ rolls),
    fold (pay _ (value _ (game r))) (choices r s () d) =
    pay _ (value _ (game r)) (next r s () d (chosen w ok f))

theorem optimal (law : WinLaw r a b) (cone : Cone a b) : Optimal r := by
  intro s x y d w ok f
  have agree := true_values law cone
  rw [branch law cone agree w ok f]
  exact (price law agree _ (show (chosen w ok f).val = pack 14 (choice x y d) from rfl)).symm

#print axioms true_values
#print axioms optimal
end
end DoubleSix.Lone
