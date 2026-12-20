import DoubleSix.CornerLeast
import DoubleSix.CashEngine

/-! Exact safe prices, an explicit executable policy program and a
strict gap at a reachable owned position. -/
namespace DoubleSix.Reduced.Corner
open DoubleSix.Cash DoubleSix.Cash.Code
open Place
variable (i : Bool)

theorem least : IsLeast {x | step turn i x=x} (table i) := by
  refine ⟨fixed i,?_⟩
  intro x hx
  change step turn i x = x at hx
  rintro ⟨s,p,b⟩
  cases s with
  | barOne => exact bar_lower hx _ (.inl rfl) _ _
  | barTwo => exact bar_lower hx _ (.inr rfl) _ _
  | ace => rw [safe_ace hx]; exact le_rfl
  | deuce =>
    obtain ⟨u,v,w,z⟩ := safe_deuce hx
    by_cases h : p=i
    · subst p
      cases b
      · simpa only [table,if_pos rfl,if_true,Bool.false_eq_true,if_false] using u
      simpa only [table,if_pos rfl,if_true] using v
    have ne : p = !i := by cases p <;> cases i <;> simp_all
    subst p
    cases b
    · simpa only [table,if_neg h,Bool.false_eq_true,if_false,neg_div] using w
    simpa only [table,if_neg h,if_pos rfl,if_true] using z

def unitPay (p : Bool) : ℚ := if p then -1 else 1

def outcome (p b : Bool) : Option Place → Raw Key
| none => .pay (unitPay p)
| some s => .next (s,!p,!b)

def picks (p b : Bool) : List (Option Place) → Raw Key
| [] => .pay (unitPay p)
| [t] => outcome p b t
| t::u::ts => .fork p (outcome p b t) (picks p b (u::ts))

def drawDice (s : Place) (p b : Bool) : Raw Key :=
  let move r := picks p b (menu s r)
  .toss 1 (.toss 1 (move (1,1)) (move (1,2))) (.toss 1 (move (2,1)) (move (2,2)))

def machine : Key → Raw Key := fun ⟨s,p,b⟩ =>
  if b then .fork p (drawDice s p true)
    (.fork (!p) (.pay (unitPay p)) (.raise (drawDice s p false)))
  else drawDice s p false

theorem pay_eq (p : Bool) : (unitPay p : ℝ) = signed p 1 := by cases p <;> simp [unitPay,signed]

theorem picks_eq (p b : Bool) (l : List (Option Place)) :
    real (picks p b l) = choose p b l := by
  have leaf (t) : real (outcome p b t) = result p b t := by
    cases t <;> simp only [outcome,real,pay_eq,result]
  induction l with
  | nil => simp only [picks,real,pay_eq,choose]
  | cons t ts ih =>
    cases ts with
    | nil => exact leaf _
    | cons u us => rw [picks,choose,real,leaf,ih]

theorem machine_eq (s : Key) : real (machine s) = turn s := by
  have roll_eq (s p b) : real (drawDice s p b) = roll s p b := by
    simp only [drawDice,roll,real,picks_eq]
  rcases s with ⟨s,p,_|_⟩ <;> simp [machine,turn,real,roll_eq,pay_eq]

def keys := places.flatMap fun s =>
  [(s,false,false),(s,false,true),(s,true,false),(s,true,true)]

def input : Pivot.Program Key := ⟨keys,machine,i⟩

theorem model : (input i).Target turn (table i) := by
  refine ⟨?_,machine_eq,legal_game,least i,box i⟩
  rintro ⟨s,p,b⟩
  change (s,p,b) ∈ keys
  cases s <;> cases p <;> cases b <;> decide +kernel

def solution := (input i).run (model i).terminates
noncomputable def bot := (solution i).actor (model i)

theorem optimal (s : Key) :
    Entry.Security turn i (bot i) (turn s) none (table i s) ∧
    IsGreatest (Entry.guarantees turn i (turn s)) (table i s) :=
  (solution i).optimal (model i) _

def root : Key := (barOne,false,true)

theorem counterexample :
    chain ((3,4),(3,4)) Right.centered true history (board barOne,Right.roller) ∧
    IsGreatest (Entry.guarantees turn false (turn root)) (1/7) ∧
    IsGreatest (Entry.guarantees turn true (turn root)) (-2/7) ∧
    ¬ Entry.saddle turn (turn root) :=
  ⟨reachable,(optimal false root).2,(optimal true root).2,no_saddle _ (.inl rfl) _ _⟩

#print axioms model
#print axioms optimal
#print axioms counterexample
end DoubleSix.Reduced.Corner
