import DoubleSix.CashTab
import DoubleSix.CashPhases

/-! A successful sweep determines both controller functions. Each
state table is materialized before use, including in reserve mode. -/
namespace DoubleSix.Cash.Code.Job
variable {S : Type} [DecidableEq S] (J : Job S)

def act (q : J.Accepted) : Mode → Raw S → Bool
| none => greedy J.side q.val.x
| some 0 => fun _ => true
| some (m+1) => greedy J.side (J.reserve m)

def track (q : J.Accepted) : Mode → Raw S → Bool → Mode
| some m,.next _,_ => some (m-1)
| none,.fork p l r,b => if p=J.side then none else
    if b then strict J.side J.value q.val.n l r else strict J.side J.value q.val.n r l
| z,_,_ => z

namespace Sound
variable {J} {G : Game S} (h : J.Sound G) (q : J.Accepted)

theorem passed (h : J.Sound G) (q : J.Accepted) :
    good G J.side (liftQ J.value) (series G J.side q.val.n) := by
  rw [← h.vec,← q.val.agree]
  exact (h.success q.val.x).mp q.property

noncomputable def scheme (h : J.Sound G) (q : J.Accepted) :
    Witness G J.side (liftQ J.value) :=
  witness h.legal h.least.1 (fun s => (h.edge s).le) q.val.n (h.passed q)

theorem table_price : liftQ q.val.x = (h.scheme q).v := by
  rw [Batch.x,q.val.agree]; exact h.vec _

theorem play (c : Mode) (t : Raw S) :
    pureBit (J.act q c t) = (h.scheme q).actor.pick c (real t) := by
  cases c with
  | none =>
    change pureBit (greedy J.side q.val.x t) = pick J.side (h.scheme q).v (real t)
    rw [greedy_eq,h.table_price]
  | some n =>
    cases n with
    | zero => rfl
    | succ n =>
      change pureBit (greedy J.side (J.reserve n) t) = pick J.side (ordinary G J.side n) (real t)
      rw [greedy_eq,h.saves]

theorem watch (c : Mode) (t : Raw S) (b : Bool) :
    J.track q c t b = (h.scheme q).actor.update c (real t) b := by
  cases c <;> cases t <;> try rfl
  simp only [track,Witness.actor,Witness.watch,real,strict_eq]
  rfl

theorem optimum [Finite S] (s : S) :
    Entry.Security G J.side (h.scheme q).actor (G s) none (liftQ J.value s) ∧
    IsGreatest (Entry.guarantees G J.side (G s)) (liftQ J.value s) := by
  let w := h.scheme q
  have p := Entry.optimal w h.legal h.inside (G s) (w.apart s)
  have eq : bell J.side (liftQ J.value) (G s) = liftQ J.value s := congrFun w.fixed s
  rwa [eq] at p

#print axioms play
#print axioms watch
#print axioms optimum
end Sound
end DoubleSix.Cash.Code.Job
