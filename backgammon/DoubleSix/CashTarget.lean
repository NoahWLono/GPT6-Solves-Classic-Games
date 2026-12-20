import DoubleSix.CashFreeze
import DoubleSix.CashLinear

/-! Recovery from a rules program with no vector of prices as input.
Every candidate is tested against the actual (unfrozen) equations.
This also certifies which fixed point was obtained. -/
namespace DoubleSix.Cash.Pivot
open Code Function
variable {S : Type}

structure Program (S : Type) where
  keys : List S
  turn : S → Raw S
  side : Bool

namespace Program
variable (P : Program S)

def job (x : S → ℚ) : Job S := ⟨P.keys,P.turn,P.side,x⟩

def check (x v : S → ℚ) : Bool :=
  (P.job x).accept v && P.keys.all fun s =>
    decide (stepQ P.turn P.side x s = x s ∧ |x s| ≤ 3)

structure Target (G : Game S) (a : S → ℝ) : Prop where
  covers : ∀ s, s ∈ P.keys
  link : ∀ s, real (P.turn s) = G s
  legal : Rules G
  least : IsLeast {x | step G P.side x = x} a
  inside : ∀ s, |a s| ≤ 3

variable {P} {G : Game S} {a : S → ℝ} (h : P.Target G a)
namespace Target
include h

theorem edge (s : S) : -4 < a s := by linarith [(abs_le.mp (h.inside s)).1]

theorem iff_check (x v : S → ℚ) :
    P.check x v = true ↔ good G P.side (liftQ x) (liftQ v) ∧
      step G P.side (liftQ x) = liftQ x ∧ ∀ s, |liftQ x s| ≤ 3 := by
  have cut (s : S) : -4 < liftQ v s ↔ -4 < v s := by unfold liftQ;norm_cast
  have box (s : S) : |liftQ x s| ≤ 3 ↔ |x s| ≤ 3 := by unfold liftQ;norm_cast
  have eq (s : S) : liftQ (stepQ P.turn P.side x) s = liftQ x s ↔
      stepQ P.turn P.side x s = x s := by unfold liftQ;norm_cast
  simp only [check,Job.accept,job,Bool.and_eq_true,List.all_eq_true,tests_iff,
    decide_eq_true_eq,h.link,good,cut,box,← step_cast P.turn G h.link,funext_iff,eq]
  exact ⟨fun e => ⟨fun s => e.1 s (h.covers s),fun s => (e.2 s (h.covers s)).1,
      fun s => (e.2 s (h.covers s)).2⟩,
    fun e => ⟨fun s _ => e.1 s,fun s _ => ⟨e.2.1 s,e.2.2 s⟩⟩⟩

theorem certified [Finite S] (n : ℕ) (x v : S → ℚ)
    (paid : liftQ v = series G P.side n) (yes : P.check x v = true) : liftQ x = a := by
  obtain ⟨p,f,b⟩ := (h.iff_check x v).mp yes
  rw [paid] at p
  have lo : initial ≤ liftQ x := fun s => le_trans (by norm_num : (-4:ℝ) ≤ -3) (abs_le.mp (b s)).1
  let w := witness h.legal f lo n p
  obtain ⟨_,bound⟩ := best h.legal h.least h.inside
  refine le_antisymm ?_ (h.least.2 f)
  intro s
  exact (bound s).2.2 ⟨Mode,w.actor,none,w.guarantee h.legal
    (fun t => (abs_le.mp (b t)).2) s⟩

theorem success {x : S → ℚ} (eq : liftQ x = a) : (P.job x).Sound G := by
  refine ⟨h.covers,h.link,h.legal,?_,?_⟩
  · simp only [job,eq]; exact h.least
  · simp only [job,eq]; exact h.inside

end Target

variable [DecidableEq S] (P)
def candidate (v : S → ℚ) := solve P.keys (policy P.side v P.turn)

def attempt (v : S → ℚ) := P.check (P.candidate v).read v

variable {P}
namespace Target
include h

theorem sequence (n : ℕ) :
    liftQ ((P.job 0).vector n) = series G P.side n := by
  have store_eq (x : S → ℚ) : (store P.keys x).read = x :=
    funext fun s => stored _ _ s (h.covers s)
  induction n with
  | zero => funext s; simp [liftQ,Job.vector,Job.values,Grid.read,series,initial]
  | succ n ih =>
    unfold Job.vector at *
    rw [Job.values,Job.sweep]
    change liftQ (store P.keys (feeQ P.turn P.side _ _)).read = _
    rw [store_eq,fee_cast P.turn _ h.link,ih,series]

theorem recovers (n : ℕ) (v : S → ℚ) (paid : liftQ v = series G P.side n)
    (p : good G P.side a (series G P.side n)) : liftQ (P.candidate v).read = a := by
  let w := witness h.legal (show step G P.side a = a from h.least.1)
    (fun s => (h.edge s).le) n p
  exact solve_eq P.keys h.covers (bracket P.side v P.turn h.link w paid) (matches_op _ _ _)

theorem complete [Finite S] : ∃ m, ∀ n, m ≤ n →
    P.attempt ((P.job 0).vector n) = true := by
  obtain ⟨m,b⟩ := eventually_good h.legal h.least h.edge
  refine ⟨m,fun n e => ?_⟩
  have q := h.sequence n
  have p := b n e
  rw [attempt,h.iff_check,h.recovers n _ q p,q]
  exact ⟨p,h.least.1,h.inside⟩

#print axioms certified
#print axioms complete
end Target
end Program
end DoubleSix.Cash.Pivot
