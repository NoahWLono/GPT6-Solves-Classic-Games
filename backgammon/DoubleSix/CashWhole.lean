import DoubleSix.CashEngine
import DoubleSix.CashRapid

/-! Recovery of both standard prices and strategies by affine
elimination. No enumeration of rational candidates is executed. -/
namespace DoubleSix.Cash.Pivot.Whole
open Code
open DoubleSix.Enumerate (Fifteen)
open DoubleSix.Unlimited
variable (j : Bool) (size : Fifteen) (i : Bool)

def input : Program Node := ⟨Extremal.domain size,compile j,i⟩

/-- Reference extrema, used only in statements and erased proofs. -/
noncomputable def original (j : Bool) := Classical.choice (Board.solution j)
noncomputable def ref := if i then -(original j).high else (original j).low

theorem applies : (input j size i).Target (Board.table j) (ref j i) := by
  refine ⟨Extremal.covers size,compile_eq j,Board.certificate j,?_,?_⟩
  · change IsLeast {x | step (Board.table j) i x = x} (ref j i)
    cases i
    · rw [Board.compiled]; exact (original j).least
    exact turn_over (i:=false) (by rw [Board.compiled]; exact (original j).greatest)
  · intro s
    cases i
    · exact Board.box (original j).least.1 _
    change |(-(original j).high) s| ≤ 3
    rw [Pi.neg_apply,abs_neg]
    exact Board.box (original j).greatest.1 _

def compute := (input j size i).run (applies j size i).terminates
def value := (compute j size i).amount
def quote (t : Raw Node) := evalQ i (value j size i) t
def choose := (compute j size i).pick
def update := (compute j size i).watch
def index := (compute j size i).final.n

noncomputable def w := ((compute j size i).verified (applies j size i)).scheme
  (compute j size i).certificate
noncomputable def bot := (w j size i).actor

theorem real_value : liftQ (value j size i) = ref j i :=
  (compute j size i).solves (applies j size i)

theorem equals : value j size i = exactQ j size i := by
  have m := (sound j size i).least
  have n := (applies j size i).least
  have e : liftQ (value j size i) = liftQ (exactQ j size i) :=
    (real_value j size i).trans (le_antisymm (n.2 m.1) (m.2 n.1))
  funext s
  simpa only [liftQ,Rat.cast_inj] using congrFun e s

theorem prices (t : Raw Node) : quote j size i t = price j size i t := by
  rw [quote,equals,price]

theorem actions (c : Mode) (t : Raw Node) (b : Bool) :
    pureBit (choose j size i c t) = (bot j size i).pick c (real t) ∧
    update j size i c t b = (bot j size i).update c (real t) b :=
  (compute j size i).policy_ok (applies j size i) c t b

theorem optimal (t : Raw Node) (h : Board.Phase j (real t)) :
    Entry.Security (Board.table j) i (bot j size i) (real t) none (quote j size i t) ∧
    IsGreatest (Entry.guarantees (Board.table j) i (real t)) (quote j size i t : ℝ) := by
  rw [quote,eval_cast]
  have b := (compute j size i).verified (applies j size i)
  exact Entry.optimal (w j size i) (Board.certificate j) b.inside _
    (Board.ready _ h)

def agree (t : Raw Node) := decide (quote j size false t = -quote j size true t)

theorem eq_iff (t : Raw Node) (h : Board.Phase j (real t)) :
    agree j size t = true ↔ Entry.saddle (Board.table j) (real t) := by
  rw [agree,prices,prices]
  exact test_saddle _ _ _ h

theorem start : agree j size (opening j) = true ↔
    Entry.saddle (Board.table j) (Board.fresh j) := by
  have e := eq_iff j size (opening j) (by rw [opening_eq]; exact .opening)
  rwa [opening_eq] at e

#print axioms real_value
#print axioms optimal
#print axioms actions
#print axioms start
end DoubleSix.Cash.Pivot.Whole
