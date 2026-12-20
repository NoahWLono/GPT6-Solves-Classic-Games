import DoubleSix.CashDice
import DoubleSix.Personal

/-! Compile the actual legal checker choices and cube protocol. Currency
is measured per current stake, so an accepted offer is a raise node. -/
namespace DoubleSix.Cash.Board
open DoubleSix.Full DoubleSix.Unlimited DoubleSix.Arena DoubleSix.Executable
open DoubleSix.Bear (rolls)
open DoubleSix.Rules (Roll)
noncomputable section

abbrev Shot (s : Node) (r : Roll) := Leaf (layout Rights) s r

def finish {s : Node} {r : Roll} (l : Shot s r) : Tree Node :=
  l.target.elim Tree.pay Tree.next

def menu (j : Bool) (s : Node) (r : Roll) :=
  choices (terms (unitRoll j)) s s.2.2 r

def checkers (j : Bool) (s : Node) (r : Roll) : Tree Node :=
  branches finish (menu j s r)

def roll (j : Bool) (s : Node) := lottery (checkers j s) rolls

def response (j : Bool) (s : Node) :=
  Tree.fork (!s.2.1) (.pay (signed s.2.1 1)) (.raise (roll j (afterTake s)))

def table (j : Bool) : Cash.Game Node := fun s =>
  if mayOffer s then .fork s.2.1 (roll j s) (response j s) else roll j s

theorem plain_play (j : Bool) (s : Node) (r : Roll) (t : Plays s r) :
    plain (finish (Full.next (terms (unitRoll j)) s s.2.2 r t)) := by
  classical
  simp only [finish,Full.next]
  split
  · simp only [Sum.elim_inl,plain,terms,unitRoll,Cube.factor]
    split_ifs <;> norm_num
  exact trivial

theorem plain_menu (j : Bool) (s : Node) (r : Roll) : plain (checkers j s r) :=
  plain_tree finish _ _ _ _ (plain_play j s r)

theorem plain_roll (j : Bool) (s : Node) : plain (roll j s) :=
  plain_lottery _ (plain_menu j s) rolls

theorem legal (j : Bool) (s : Node) :
    valid (table j s) ∧ (∀ i, quiet i (table j s)) ∧
    ∀ B, 3 ≤ B → cash (fun _ => B) (table j s) ≤ 2*B := by
  obtain ⟨v,u,w⟩ := plain_ok _ (plain_roll j s)
  obtain ⟨a,_,b⟩ := plain_ok _ (plain_roll j (afterTake s))
  rw [table]
  split
  · refine ⟨⟨v,⟨?_,a⟩⟩,?_,?_⟩
    · simp [valid,abs_signed]
    · intro i
      exact ⟨u i, fun ne => ⟨trivial,fun bad => by
        cases h : s.2.1 <;> cases i <;> simp_all only [Bool.not_true,Bool.not_false,ne_eq,
          not_true_eq_false]⟩⟩
    intro B hb
    change max (cash _ _) (max |signed s.2.1 1| (2 * cash _ _)) ≤ 2*B
    rw [abs_signed,abs_one]
    exact max_le ((w B hb).trans (by linarith)) (max_le (by linarith)
      (mul_le_mul_of_nonneg_left (b B hb) (by norm_num)))
  exact ⟨v,u,fun B hb => (w B hb).trans (by linarith)⟩

theorem leaf_price (x : Node → ℝ) {s : Node} {r : Roll} (l : Shot s r) :
    bell false x (finish l) = pay (layout Rights) x l := by
  unfold finish pay
  cases l.target <;> rfl

theorem menu_price (j : Bool) (x : Node → ℝ) (s : Node) (r : Roll) :
    bell false x (checkers j s r) = fold (pay (layout Rights) x) (menu j s r) := by
  simp only [checkers,branches_bell,leaf_price]

theorem dice : rolls ≠ [] := fun h => by
  have m := Bear.mass.1
  rw [h] at m
  contradiction

theorem roll_price (j : Bool) (x : Node → ℝ) (s : Node) :
    bell false x (roll j s) = R j x s := by
  rw [roll,mean _ (bell false x) (fun _ _ _ => rfl) _ dice,Bear.mass.1]
  simp only [menu_price,Nat.cast_ofNat]
  rfl

theorem compiled (j : Bool) : step (table j) false = F j := by
  funext x s
  rw [step,table,F]
  by_cases can : mayOffer s
  · rw [if_pos can,if_pos can,response]
    cases d : s.2.1 <;> simp [bell,signed,roll_price]
  rw [if_neg can,if_neg can,roll_price]

#print axioms compiled
end
end DoubleSix.Cash.Board
