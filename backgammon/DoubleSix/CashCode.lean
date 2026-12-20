import DoubleSix.CashPhases
import DoubleSix.CashCompile
import DoubleSix.CashActions
import DoubleSix.Extremal

/-! A total rational algorithm for the two safe prices, the equality
decision and optimal safe policies at every ordinary standard-board
root. Its global enumeration is intended as a decidability result. -/
namespace DoubleSix.Cash.Code
open DoubleSix.Enumerate (Fifteen)
open DoubleSix.Executable (embed)
open DoubleSix.Unlimited
variable (j : Bool) (size : Fifteen) (i : Bool)

def exactQ : Node → ℚ :=
  if i then -(Extremal.upper j size) else Extremal.lower j size

theorem lower_cast : liftQ (exactQ j size false) = embed (Extremal.lower j size) := rfl

theorem upper_cast : liftQ (exactQ j size true) = -embed (Extremal.upper j size) := by
  funext s
  change ((-Extremal.upper j size s : ℚ) : ℝ) = -((Extremal.upper j size s : ℚ) : ℝ)
  rw [Rat.cast_neg]

def task : Job Node :=
  ⟨Extremal.domain size,compile j,i,exactQ j size i⟩

theorem sound : (task j size i).Sound (Board.table j) := by
  obtain ⟨lo,hi,_⟩ := Extremal.solves j size
  refine ⟨Extremal.covers size,compile_eq j,Board.certificate j,?_,?_⟩
  · change IsLeast {x | step (Board.table j) i x = x} (liftQ (exactQ j size i))
    cases i
    · rw [lower_cast,Board.compiled]; exact lo
    rw [upper_cast]
    exact turn_over (i:=false) (by rw [Board.compiled]; exact hi)
  · intro s
    change |liftQ (exactQ j size i) s| ≤ 3
    cases i
    · rw [lower_cast]; exact Board.box lo.1 _
    rw [upper_cast,Pi.neg_apply,abs_neg]
    exact Board.box hi.1 _

def controller : Job.Plan Node :=
  (task j size i).solve (sound j size i).complete

noncomputable def actor : Actor Node Mode :=
  ((sound j size i).proof (sound j size i).complete).actor

theorem actions (c : Mode) (t : Raw Node) (b : Bool) :
    pureBit ((controller j size i).choose c t) = (actor j size i).pick c (real t) ∧
    (controller j size i).update c t b = (actor j size i).update c (real t) b :=
  ⟨(sound j size i).choose_eq _ _ _,(sound j size i).update_eq _ _ _ _⟩

def price (t : Raw Node) := evalQ i (exactQ j size i) t

theorem attains (t : Raw Node) (h : Board.Phase j (real t)) :
    Entry.Security (Board.table j) i (actor j size i) (real t) none (price j size i t) ∧
    IsGreatest (Entry.guarantees (Board.table j) i (real t)) (price j size i t : ℝ) := by
  rw [price,eval_cast]
  let w := (sound j size i).proof (sound j size i).complete
  exact Entry.optimal w (Board.certificate j) (sound j size i).inside _ (Board.ready w h)

def agree (t : Raw Node) :=
  decide (price j size false t = -price j size true t)

theorem test_saddle (t : Raw Node) (h : Board.Phase j (real t)) :
    agree j size t = true ↔ Entry.saddle (Board.table j) (real t) := by
  have a := (attains j size false t h).2
  have b := (attains j size true t h).2
  obtain ⟨lo,hi,_⟩ := Extremal.solves j size
  have le : (price j size false t : ℝ) ≤ -(price j size true t : ℝ) := by
    rw [price,price,eval_cast,eval_cast,lower_cast,upper_cast]
    have eq : bell true (-embed (Extremal.upper j size)) (real t) =
        -bell false (embed (Extremal.upper j size)) (real t) := exchange false _ _
    rw [eq,neg_neg]
    exact bell_mono _ (lo.2 hi.1) _
  rw [Entry.eq_iff le a (by simpa only [neg_neg] using b),agree,decide_eq_true_eq]
  norm_cast

theorem start : agree j size (opening j) = true ↔
    Entry.saddle (Board.table j) (Board.fresh j) := by
  have eq := test_saddle j size (opening j) (by rw [opening_eq]; exact .opening)
  rwa [opening_eq] at eq

#print axioms actions
#print axioms attains
#print axioms test_saddle
#print axioms start
end DoubleSix.Cash.Code
