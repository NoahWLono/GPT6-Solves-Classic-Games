import DoubleSix.CashEliminate
import DoubleSix.CashTab

/-! A finite column-sampling implementation of the pivot theorem.
No inverse, global enumeration of prices or symbolic expansion of the
composed affine operators is required. -/
namespace DoubleSix.Cash.Pivot
open Code Function
variable {S : Type} [DecidableEq S] {K : Type} [Zero K] [One K]

def probe : Option S → S → K
| none => 0
| some j => unit j

theorem probe_lift (j : Option S) : liftQ (probe j) = probe j := by
  funext s
  cases j with
  | none => simp [probe,liftQ]
  | some j =>
    by_cases e : s=j
    · rw [e,liftQ,probe,unit,update_self,probe,unit,update_self,Rat.cast_one]
    rw [liftQ,probe,unit,update_of_ne e,probe,unit,update_of_ne e]
    exact Rat.cast_zero

abbrev Matrix (S : Type) := List (Option S × Grid S)

def columnAt (j : Option S) : Matrix S → Grid S
| [] => .seed
| (k,g)::xs => if j=k then g else columnAt j xs

def read (M : Matrix S) (j : Option S) := (columnAt j M).read

def record (keys : List S) (f : Option S → S → ℚ) : Matrix S :=
  (none :: keys.map some).map fun j => (j,store keys (f j))

variable (keys : List S) (all : ∀ j, j ∈ keys)
include all in
theorem read_record (f : Option S → S → ℚ) (j : Option S) :
    read (record keys f) j = f j := by
  have hit (l : List (Option S)) (m : j ∈ l) :
      columnAt j (l.map fun i => (i,store keys (f i))) = store keys (f j) := by
    induction l with
    | nil => contradiction
    | cons i l ih =>
      rw [List.map_cons,columnAt]
      split
      next e => rw [e]
      next ne => exact ih ((List.mem_cons.mp m).resolve_left ne)
  have mem : j ∈ none :: keys.map some := by
    cases j with
    | none => simp
    | some s => exact List.mem_cons_of_mem _ (List.mem_map_of_mem (all s))
  unfold read record
  rw [hit _ mem]
  exact funext fun s => stored _ _ s (all s)

/-- The table has only D+1 columns even after many pivots. -/
def sample (R : Operator S ℚ) := record keys (fun j => R (probe j))

def move (M : Matrix S) (k : S) : Matrix S :=
  let column := fun s => read M (some k) s - read M none s
  let p := 1-column k
  record keys fun j =>
    let row := read M j
    let factor := (row k-probe j k)/p
    fun s => row s + factor*column s

def solve (R : Operator S ℚ) : Grid S :=
  columnAt none (keys.foldl (move keys) (sample keys R))

def models (M : Matrix S) (T : Operator S ℝ) :=
  ∀ j : Option S, liftQ (read M j) = T (probe j)

variable {M : Matrix S} {T : Operator S ℝ} {R : Operator S ℚ}

include all in
theorem represents (same : ∀ x, liftQ (R x) = T (liftQ x)) :
    models (sample keys R) T := by
  intro j
  rw [sample,read_record keys all,same,probe_lift]

include all in
theorem advances (h : models M T) (k : S) :
    models (move keys M k) (reduce T k) := by
  intro j
  simp only [move,read_record keys all]
  funext s
  have eq (u : Option S) (i : S) : (read M u i : ℝ) = T (probe u) i := congrFun (h u) i
  have input : ((probe j k : ℚ) : ℝ) = probe j k := congrFun (probe_lift j) k
  simp only [liftQ,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_one,Rat.cast_sub,eq,input]
  rfl

include all in
theorem moves (h : models M T) (l : List S) :
    models (l.foldl (move keys) M) (eliminate T l) := by
  induction l generalizing M T with
  | nil => exact h
  | cons k l ih => exact ih (advances keys all h k)

include all in
theorem solve_eq {v a : S → ℝ}
    (h : Bracket T v a) (same : ∀ x, liftQ (R x) = T (liftQ x)) :
    liftQ (solve keys R).read = a :=
  ((moves keys all (represents keys all same) keys) none).trans (recover h keys all h.fixed)

#print axioms solve_eq
end DoubleSix.Cash.Pivot
