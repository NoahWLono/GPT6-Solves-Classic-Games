import DoubleSix.TiltProgram
import DoubleSix.ElimSolve
import DoubleSix.Extremal

/-! An executable exact critical-ratio calculation with a complete
state vector. The exhaustive domain and symbolic expansion preclude
running the standard case on current hardware. -/
namespace DoubleSix.Tilt.Code
open DoubleSix.Unlimited DoubleSix.Piecewise
open DoubleSix.Enumerate (Fifteen)
open DoubleSix.Eliminate (feasible maximize)

def diff (a b : E) := Expr.add a (.scale (-1) b)

def equalAt (s : Node) : E :=
  .pick false (diff (.state (some s)) (complete s))
    (diff (complete s) (.state (some s)))

def rows : List Node → E
| [] => .scale (-1) start
| s::ss => .pick false (equalAt s) (rows ss)

def system (size : Fifteen) : E :=
  .pick false (diff (.number 1) (.state none))
    (.pick false (diff (.state none) (.number 2)) (rows (Extremal.domain size)))

theorem diff_eq (x : Label → ℝ) (a b : E) :
    value x (diff a b) = value x a - value x b := by
  simp [diff,value,sub_eq_add_neg]

theorem equal_ok (x : Label → ℝ) (s : Node) :
    value x (equalAt s) ≤ 0 ↔ update (x none) (book x) s=book x s := by
  rw [equalAt,value,if_neg Bool.false_ne_true,max_le_iff,diff_eq,diff_eq,complete_eq,
    value,sub_nonpos,sub_nonpos]
  exact ⟨fun h => le_antisymm h.2 h.1,fun e => ⟨e.ge,e.le⟩⟩

theorem rows_ok (x : Label → ℝ) (l : List Node) :
    value x (rows l) ≤ 0 ↔
      0 ≤ opening (x none) (book x) ∧ ∀ s ∈ l, update (x none) (book x) s=book x s := by
  induction l with
  | nil => simp [rows,value,start_eq]
  | cons s l ih =>
    rw [rows,value,if_neg Bool.false_ne_true,max_le_iff,equal_ok,ih]
    simp only [List.forall_mem_cons,and_left_comm]

variable (size : Fifteen)

theorem system_ok (x : Label → ℝ) :
    feasible (system size) x ↔
      1 ≤ x none ∧ x none ≤ 2 ∧ boxed (book x) ∧
        update (x none) (book x)=book x ∧ 0 ≤ opening (x none) (book x) := by
  simp only [feasible,system,value,Bool.false_eq_true,if_false,max_le_iff,diff_eq,
    sub_nonpos,Rat.cast_ofNat,Rat.cast_one,rows_ok]
  constructor
  · rintro ⟨⟨lo,hi,a,e⟩,b⟩
    exact ⟨lo,hi,fun s => b (some s),funext fun s => e s (Extremal.covers size s),a⟩
  rintro ⟨lo,hi,b,e,a⟩
  refine ⟨⟨lo,hi,a,fun s _ => congrFun e s⟩,?_⟩
  rintro (_|s)
  · exact ⟨by linarith only [lo],by linarith only [hi]⟩
  exact b s

def keys : List Label := (Extremal.domain size).map some

def solve : Label → ℚ := maximize none (keys size) (system size)

theorem optimal {x : Label → ℝ} (ok : feasible (system size) x) :
    feasible (system size) (Piecewise.cast (solve size)) ∧
      x none ≤ Piecewise.cast (solve size) none := by
  apply Eliminate.solves _ _ _ (by simp [keys]) _ ok
  rintro (_|s)
  · exact List.mem_cons_self
  exact List.mem_cons_of_mem _ (List.mem_map_of_mem (Extremal.covers _ s))

def ratio : ℚ := solve size none
def table (s : Node) : ℚ := solve size (some s)

theorem solves :
    (ratio size:ℝ)=critical ∧ boxed (Piecewise.cast (table size)) ∧
    update critical (Piecewise.cast (table size)) = Piecewise.cast (table size) ∧
    0 ≤ opening critical (Piecewise.cast (table size)) := by
  obtain ⟨b,bd,eq,g⟩ := (finite_test Tilt.start stop).mp threshold
  let x : Label → ℝ := fun k => k.elim critical b
  have e : feasible (system size) x :=
    (system_ok size x).mpr ⟨Tilt.start,stop,bd,eq,g⟩
  obtain ⟨a,h⟩ := optimal size e
  obtain ⟨lo,hi,bb,ee,oo⟩ := (system_ok size _).mp a
  have s := ((finite_test lo hi).mpr ⟨_,bb,ee,oo⟩).le
  have p := le_antisymm s h
  rw [p] at ee oo
  exact ⟨p,bb,ee,oo⟩

#print axioms solves
end DoubleSix.Tilt.Code
