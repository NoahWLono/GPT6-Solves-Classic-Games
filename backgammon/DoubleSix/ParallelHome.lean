import DoubleSix.HomeAll
import DoubleSix.LaneCheck

/-! For all opponents simultaneously, check the unscaled decisive
probability. Column k stores the complement when side k is waiting,
so maxima can be computed directly. The leading player's price is an
explicit function of these columns and needs no additional storage. -/
namespace DoubleSix.Endgame
open DoubleSix.Rules DoubleSix.Rules.Race
open DoubleSix.Bear (rolls)
open DoubleSix.Lanes

structure Sheet extends Chart where
  n : Nat
  b : Nat
  q : Nat
  col : Nat → Nat

namespace Sheet
variable (w : Sheet)

def val (k : Nat) := Lanes.get (w.b+1) (w.col k)
def single (i j : Nat) := 2*w.q - w.val j (i-1)
def figure (clip : Bool) (j k : Nat) :=
  if clip then max w.q (w.val k j) else w.val k j
def cell (clip : Bool) (l : List Nat) (j : Nat) :=
  (l.map (w.figure clip j)).foldr max 0
def field (clip : Bool) (i j : Nat) :=
  (rolls.map (fun r => w.cell clip (w.menu i r) j)).sum

def book : Book where
  toChart := w.toChart
  h := 36*w.q
  count := w.n+1
  win i j := if i=0 ∨ j=0 then 2*(36*w.q)+1 else 36*w.single i j
  lead i j := w.field true i (j-1)

def choose (l : List Nat) :=
  (l.map w.col).foldr (high w.b w.n) 0
def vector (i : Nat) := (rolls.map (fun r => w.choose (w.menu i r))).sum
def slice (i : Nat) :=
  pack (w.b+1) w.n (fun j => w.single i (j+1))

def Columns := 0 < w.q ∧ 36*(2*w.q) < 2^w.b ∧
  w.col 0 = broadcast w.b w.n (2*w.q) ∧
  ∀ k < w.n+1, Fits w.b w.n (2*w.q) (w.col k)

instance : Decidable w.Columns := by unfold Columns; infer_instance

def Flat (i : Nat) := w.vector i = 36*w.slice i
instance (i : Nat) : Decidable (w.Flat i) := by unfold Flat; infer_instance

def Legal (i : Nat) := ∀ r ∈ rolls, Covers w.toChart i r ∧ ∀ k ∈ w.menu i r, k < w.n+1
instance (i : Nat) : Decidable (w.Legal i) := by unfold Legal; infer_instance

variable {w} {i j k : Nat} {l : List Nat}
theorem Columns.size (h : w.Columns) : 2*w.q < 2^w.b := by have := h.2.1; omega

theorem Columns.ok (h : w.Columns) (hk : k < w.n+1) :
    pack (w.b+1) w.n (w.val k) = w.col k ∧ ∀ j < w.n, w.val k j ≤ 2*w.q :=
  decode (h.2.2.2 k hk) h.size

theorem Columns.unit (h : w.Columns) (hj : j < w.n) : w.val 0 j = 2*w.q := by
  have sm : Small (w.b+1) w.n (fun _ => 2*w.q) := Small.next fun _ _ => h.size
  rw [val,h.2.2.1,digits,unpack sm hj]

theorem Columns.join (h : w.Columns) (e : ∀ k ∈ l, k < w.n+1) :
    w.choose l = pack (w.b+1) w.n (w.cell false l) ∧
      ∀ j < w.n, w.cell false l j ≤ 2*w.q := by
  induction l with
  | nil =>
    constructor
    · exact (Lanes.zero _ _).symm
    exact fun _ _ => Nat.zero_le _
  | cons k l ih =>
    obtain ⟨p,a⟩ := ih (fun t ht => e t (List.mem_cons_of_mem _ ht))
    obtain ⟨c,d⟩ := h.ok (e k List.mem_cons_self)
    have u : Small w.b w.n (w.val k) := fun j hj => (d j hj).trans_lt h.size
    have v : Small w.b w.n (w.cell false l) := fun j hj => (a j hj).trans_lt h.size
    constructor
    · change high _ _ (w.col k) (w.choose l) = _
      rw [p,← c,high_eq u v]
      rfl
    intro j hj
    exact max_le (d j hj) (a j hj)

#print axioms Columns.join
end Sheet
end DoubleSix.Endgame
