import DoubleSix.CashSearch

/-! The actual decision bit, watcher and reserve counter use only
rational arithmetic and the generated legal turn tree. -/
namespace DoubleSix.Cash.Code
open Job
variable {S : Type}

def greedy (i : Bool) (x : S → ℚ) : Raw S → Bool
| .fork _ l r => decide (evalQ i x r ≤ evalQ i x l)
| _ => true

def strict (i : Bool) (a : S → ℚ) (n : ℕ) (l r : Raw S) : Mode :=
  if evalQ i a r < evalQ i a l then some (n+1) else none

namespace Job.Plan
variable (P : Plan S)

def witness := chargedQ P.turn P.side (cost P.k) P.n

def choose : Mode → Raw S → Bool
| none => greedy P.side P.witness
| some 0 => fun _ => true
| some (m+1) => greedy P.side (ordinaryQ P.turn P.side m)

def update : Mode → Raw S → Bool → Mode
| some m,.next _,_ => some (m-1)
| none,.fork p l r,b =>
  if p=P.side then none else
    if b then strict P.side P.value P.n l r else strict P.side P.value P.n r l
| z,_,_ => z

end Job.Plan

noncomputable def pureBit (b : Bool) := if b then Prob.left else Prob.right

theorem greedy_eq (i : Bool) (x : S → ℚ) (t : Raw S) :
    pureBit (greedy i x t) = pick i (liftQ x) (real t) := by
  cases t <;> simp [greedy,pureBit,real,pick,← eval_cast]

theorem strict_eq (i : Bool) (a : S → ℚ) (n : ℕ) (l r : Raw S) :
    strict i a n l r = monitor i (liftQ a) n (real l) (real r) := by
  simp only [strict,monitor,← eval_cast,Rat.cast_lt]

namespace Job.Sound
variable {G : Game S} {J : Job S} (h : J.Sound G) (done : J.found)

theorem choose_eq (c : Mode) (t : Raw S) :
    pureBit ((J.solve done).choose c t) = (h.proof done).actor.pick c (real t) := by
  cases c with
  | none =>
    change pureBit (greedy J.side (J.guard (J.answer done).1 (J.answer done).2) t) =
      pick J.side (h.proof done).v (real t)
    rw [greedy_eq,h.lift_guard]
  | some n =>
    cases n with
    | zero => rfl
    | succ n =>
      change pureBit (greedy J.side (ordinaryQ J.turn J.side n) t) =
        pick J.side (ordinary G J.side n) (real t)
      rw [greedy_eq,ordinary_cast J.turn G h.link]

theorem update_eq (c : Mode) (t : Raw S) (b : Bool) :
    (J.solve done).update c t b = (h.proof done).actor.update c (real t) b := by
  cases c <;> cases t <;> try rfl
  simp only [Plan.update,Witness.actor,Witness.watch,real,strict_eq]
  rfl

#print axioms choose_eq
#print axioms update_eq
end Job.Sound
end DoubleSix.Cash.Code
