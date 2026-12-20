import DoubleSix.CashTarget

/-! End-to-end cyclic solver. The only data inputs are a finite list of
state keys, the game and the player's side. Proofs giving termination
are erased. No reference price or prescribed policy is supplied. -/
namespace DoubleSix.Cash.Pivot.Program
open Code
variable {S : Type} [DecidableEq S] (P : Program S)

def stops := ∃ n, P.attempt ((P.job 0).vector n) = true

/-- The prices, the final guard and the successful sweep index.
The check is independent of how the candidate was obtained. -/
structure Result where
  value : Grid S
  final : (P.job 0).Batch
  passed : P.check value.read final.x = true

def loop (existsTest : P.stops) (z : (P.job 0).Batch)
    (small : z.n ≤ Nat.find existsTest) : P.Result :=
  let y := P.candidate z.x
  if yes : P.check y.read z.x = true then ⟨y,z,yes⟩
  else
    have lt : z.n < Nat.find existsTest := lt_of_le_of_ne small (fun eq => yes (by
      change P.attempt z.x = true
      rw [Job.Batch.x,z.agree,eq]
      exact Nat.find_spec existsTest))
    loop existsTest ((P.job 0).advance z) lt
termination_by Nat.find existsTest - z.n
decreasing_by
  change Nat.find existsTest - (z.n+1) < Nat.find existsTest - z.n
  omega

def run (existsTest : P.stops) := P.loop existsTest (P.job 0).first (Nat.zero_le _)

variable {P} {G : Game S} {a : S → ℝ}

theorem Target.terminates [Finite S] (h : P.Target G a) : P.stops := by
  obtain ⟨n,q⟩ := h.complete
  exact ⟨n,q n le_rfl⟩

theorem same_values (x : S → ℚ) (n : ℕ) :
    (P.job 0).values n = (P.job x).values n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Job.values,Job.values,ih]; rfl

namespace Result
variable (r : P.Result)

def amount := r.value.read
def plan := P.job r.amount
def certificate : r.plan.Accepted :=
  ⟨⟨r.final.n,r.final.grid,r.final.agree.trans (congrArg Grid.read (same_values r.amount _))⟩,(Bool.and_eq_true _ _).mp r.passed |>.1⟩

def pick := r.plan.act r.certificate
def watch := r.plan.track r.certificate

theorem solves [Finite S] (h : P.Target G a) : liftQ r.amount = a := by
  refine h.certified r.final.n _ _ ?_ r.passed
  rw [Job.Batch.x,r.final.agree]
  exact h.sequence _

theorem verified [Finite S] (h : P.Target G a) : r.plan.Sound G := h.success (r.solves h)

noncomputable def actor [Finite S] (h : P.Target G a) :=
  ((r.verified h).scheme r.certificate).actor

theorem policy_ok [Finite S] (h : P.Target G a) (c : Mode) (t : Raw S) (b : Bool) :
    pureBit (r.pick c t) = (r.actor h).pick c (real t) ∧
    r.watch c t b = (r.actor h).update c (real t) b :=
  ⟨(r.verified h).play _ _ _,(r.verified h).watch _ _ _ _⟩

theorem optimal [Finite S] (h : P.Target G a) (s : S) :
    Entry.Security G P.side (r.actor h) (G s) none (a s) ∧
    IsGreatest (Entry.guarantees G P.side (G s)) (a s) := by
  have p := (r.verified h).optimum r.certificate s
  change Entry.Security G P.side (r.actor h) (G s) none (liftQ r.amount s) ∧
    IsGreatest (Entry.guarantees G P.side (G s)) (liftQ r.amount s) at p
  rwa [r.solves h] at p

#print axioms run
#print axioms solves
#print axioms policy_ok
#print axioms optimal
end Result
end DoubleSix.Cash.Pivot.Program
