import DoubleSix.CashSweep

/-! Finite tables for the guard and for reserve turns. The reference
representation uses linear lookup, requiring no index assumptions. -/
namespace DoubleSix.Cash.Code
open Function
variable {S : Type} [DecidableEq S]

def fetch (s : S) : List (S × ℚ) → ℚ
| [] => 0
| (a,b)::xs => if s = a then b else fetch s xs

/-- A distinct data type prevents the compiler from moving the computation
of the entire vector inside a lookup lambda. -/
inductive Grid (S : Type) where
| seed
| data (pairs : List (S × ℚ))

def Grid.read : Grid S → S → ℚ
| .seed => fun _ => -4
| .data l => fun s => fetch s l

def store (keys : List S) (x : S → ℚ) :=
  Grid.data (keys.map fun s => (s,x s))

theorem stored (keys : List S) (x : S → ℚ) (s : S) (h : s ∈ keys) :
    (store keys x).read s = x s := by
  simp only [store,Grid.read]
  induction keys with
  | nil => contradiction
  | cons t ts ih =>
    rw [List.map_cons,fetch]
    split
    next e => rw [e]
    next ne => exact ih ((List.mem_cons.mp h).resolve_left ne)

namespace Job
variable (J : Job S)

def sweep (n : ℕ) (x : S → ℚ) :=
  store J.keys (feeQ J.turn J.side (toll n) x)

def values : ℕ → Grid S
| 0 => .seed
| n+1 => J.sweep n (values n).read

def vector (n : ℕ) := (J.values n).read

def reserve (n : ℕ) :=
  ((fun g : Grid S => store J.keys (stepQ J.turn J.side g.read))^[n] .seed).read

def accept (x : S → ℚ) : Bool := J.keys.all fun s =>
  decide (-4 < x s) && tests J.side J.value x (J.turn s)

def finishes := ∃ n, J.accept (J.vector n) = true

namespace Sound
variable {J} {G : Game S} (h : J.Sound G)
include h

theorem rows (x : S → ℚ) : (store J.keys x).read = x :=
  funext fun s => stored _ _ s (h.covers s)

theorem vec (n : ℕ) : liftQ (J.vector n) = series G J.side n := by
  induction n with
  | zero => funext s; simp [liftQ,vector,values,Grid.read,series,initial]
  | succ n ih =>
    unfold vector at *
    rw [values,sweep,h.rows,fee_cast J.turn _ h.link,ih,series]

theorem saves (n : ℕ) : liftQ (J.reserve n) = ordinary G J.side n := by
  induction n with
  | zero => funext s; simp [liftQ,reserve,Grid.read,ordinary,initial]
  | succ n ih =>
    unfold reserve ordinary at *
    rw [iterate_succ_apply',iterate_succ_apply',h.rows,step_cast J.turn _ h.link,ih]

omit [DecidableEq S] in
theorem success (x : S → ℚ) :
    J.accept x = true ↔ good G J.side (liftQ J.value) (liftQ x) := by
  simp only [accept,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq,tests_iff,h.link,good]
  have cut (s : S) : -4 < liftQ x s ↔ -4 < x s := by
    unfold liftQ
    norm_cast
  simp only [cut]
  exact ⟨fun y s => y s (h.covers s),fun y s _ => y s⟩

theorem terminates [Finite S] : J.finishes := by
  obtain ⟨n,b⟩ := eventually_good h.legal h.least h.edge
  exact ⟨n,(h.success _).mpr (by rw [h.vec]; exact b n le_rfl)⟩

end Sound

structure Batch where
  n : ℕ
  grid : Grid S
  agree : grid.read = J.vector n

def Batch.x {J : Job S} (z : J.Batch) := z.grid.read

def first : J.Batch := ⟨0,.seed,rfl⟩

def advance (z : J.Batch) : J.Batch :=
  ⟨z.n+1,J.sweep z.n z.x,by rw [Batch.x,z.agree]; rfl⟩

abbrev Accepted := {z : J.Batch // J.accept z.x = true}

def loop (h : J.finishes) (z : J.Batch) (small : z.n ≤ Nat.find h) : J.Accepted :=
  if y : J.accept z.x = true then ⟨z,y⟩
  else
    have lt : z.n < Nat.find h := lt_of_le_of_ne small (fun e => y (by
      rw [Batch.x,z.agree,e]
      exact Nat.find_spec h))
    loop h (J.advance z) lt
termination_by Nat.find h - z.n
decreasing_by
  change Nat.find h - (z.n+1) < Nat.find h - z.n
  omega

def fast (h : J.finishes) := J.loop h J.first (Nat.zero_le _)

#print axioms Sound.terminates
#print axioms fast
end Job
end DoubleSix.Cash.Code
