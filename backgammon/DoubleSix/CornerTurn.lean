import DoubleSix.CornerBoards
import DoubleSix.CashPhases

/-! Owned live cube on the four-board closure. Checker alternatives
are precisely the endpoint lists checked in CornerBoards. -/
namespace DoubleSix.Reduced.Corner
open DoubleSix.Cash
open Place
noncomputable section

instance : Finite Place := Finite.of_surjective (fun x : {p // p ∈ places} => x.val)
  (fun p => ⟨⟨p,by cases p <;> decide⟩,rfl⟩)

abbrev Key := Place × Bool × Bool
def result (p b : Bool) : Option Place → Cash.Tree Key
| none => .pay (signed p 1)
| some s => .next (s,!p,!b)

def choose (p b : Bool) : List (Option Place) → Cash.Tree Key
| [] => .pay (signed p 1)
| [t] => result p b t
| t::u::ts => .fork p (result p b t) (choose p b (u::ts))

def roll (s : Place) (p b : Bool) : Cash.Tree Key :=
  let move r := choose p b (menu s r)
  .toss (draw 1) (.toss (draw 1) (move (1,1)) (move (1,2)))
    (.toss (draw 1) (move (2,1)) (move (2,2)))

def turn : Game Key := fun ⟨s,p,b⟩ =>
  if b then .fork p (roll s p true)
    (.fork (!p) (.pay (signed p 1)) (.raise (roll s p false)))
  else roll s p false

theorem is_plain (s : Place) (p b : Bool) : plain (roll s p b) := by
  have leaf (u) : plain (result p b u) := by
    cases u <;> simp [result,plain,abs_signed]
  have h (l) : plain (choose p b l) := by
    induction l with
    | nil => simp [choose,plain,abs_signed]
    | cons u l ih =>
      cases l
      · exact leaf _
      exact ⟨leaf _,ih⟩
  exact ⟨⟨h _,h _⟩,h _,h _⟩

theorem ends (s : Place) (p b : Bool) :
    risk (fun _ => 1) (roll s p b) ≤ 3/4 := by
  have ne : barTwo ≠ barOne := by decide
  have nn : (1:Roll) ≠ (2,2) := by decide
  cases s <;> norm_num [nn,ne,Prod.mk.injEq,risk,roll,menu,choose,result,worst,draw,Prob.mix]

theorem legal_game : Rules turn := by
  constructor
  · rintro ⟨s,p,_|_⟩
    · exact (plain_ok _ (is_plain s p false)).1
    exact ⟨(plain_ok _ (is_plain s p true)).1,by simp [valid,abs_signed],
      (plain_ok _ (is_plain s p false)).1⟩
  · rintro i ⟨s,p,_|_⟩
    · exact (plain_ok _ (is_plain s p false)).2.1 i
    exact ⟨(plain_ok _ (is_plain s p true)).2.1 i,fun ne =>
      ⟨trivial,fun h => (by cases p <;> cases i <;> simp_all)⟩⟩
  · intro B hb
    rintro ⟨s,p,_|_⟩
    · exact ((plain_ok _ (is_plain s p false)).2.2 B hb).trans (by linarith)
    change max (cash _ _) (max |signed p 1| (2 * cash _ _)) ≤ 2*B
    rw [abs_signed,abs_one]
    exact max_le (((plain_ok _ (is_plain s p true)).2.2 B hb).trans (by linarith))
      (max_le (by linarith) (mul_le_mul_of_nonneg_left
        ((plain_ok _ (is_plain s p false)).2.2 B hb) (by norm_num)))
  refine ⟨1,3/4,by norm_num,?_⟩
  rintro ⟨s,p,_|_⟩
  · exact ends s p false
  change max (risk _ (roll s p true)) (max 0 (1*risk _ (roll s p false))) ≤ 3/4
  rw [one_mul]
  exact max_le (ends s p true) (max_le (by norm_num) (ends s p false))

#print axioms legal_game
end
end DoubleSix.Reduced.Corner
