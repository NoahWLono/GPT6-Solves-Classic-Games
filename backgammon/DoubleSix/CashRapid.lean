import DoubleSix.CashPartial
import DoubleSix.CashLinear
import DoubleSix.CashCode

/-! The single-pass guard on the full standard game. An effective,
opponent-independent tail bound uses the stopping index alone. -/
namespace DoubleSix.Cash.Code.Rapid
open DoubleSix.Enumerate (Fifteen)
open DoubleSix.Unlimited
variable (j : Bool) (size : Fifteen) (i : Bool)

def result := (task j size i).fast (sound j size i).terminates
def index := (result j size i).val.n
def choose := (task j size i).act (result j size i)
def update := (task j size i).track (result j size i)

noncomputable def proof := (sound j size i).scheme (result j size i)
noncomputable def bot := (proof j size i).actor

theorem choices (c : Mode) (t : Raw Node) (b : Bool) :
    pureBit (choose j size i c t) = (bot j size i).pick c (real t) ∧
    update j size i c t b = (bot j size i).update c (real t) b :=
  ⟨(sound j size i).play _ _ _,(sound j size i).watch _ _ _ _⟩

theorem optimal (t : Raw Node) (h : Board.Phase j (real t)) :
    Entry.Security (Board.table j) i (bot j size i) (real t) none (price j size i t) ∧
    IsGreatest (Entry.guarantees (Board.table j) i (real t)) (price j size i t : ℝ) := by
  rw [price,eval_cast]
  let w := proof j size i
  exact Entry.optimal w (Board.certificate j) (sound j size i).inside _ (Board.ready w h)

def budget (N : ℕ) : ℚ :=
  ((3+3*(36^1260*1260)+1)*2^(N+1)-1)*max 1 (7/toll N)

def bound (N n : ℕ) := (1-1/budget N)^n * (2*budget N)

theorem budget_eq : (budget (index j size i) : ℝ) =
    (proof j size i).limit (Board.pool j) := by
  rw [Witness.limit_eq,Board.plain_bound]
  simp only [budget,Rat.cast_mul,Rat.cast_sub,Rat.cast_add,Rat.cast_pow,Rat.cast_ofNat,
    Rat.cast_one,Rat.cast_max,Rat.cast_div]
  rfl

theorem ratio_eq :
    ((1-1/budget (index j size i) : ℚ) : ℝ) = (proof j size i).ratio (Board.pool j) := by
  simp only [Rat.cast_sub,Rat.cast_one,Rat.cast_div,budget_eq,Witness.ratio]

theorem bound_eq (n : ℕ) :
    (bound (index j size i) n : ℝ) =
      (proof j size i).ratio (Board.pool j)^n * (2*(proof j size i).limit (Board.pool j)) := by
  rw [bound,Rat.cast_mul,Rat.cast_pow,ratio_eq,Rat.cast_mul,Rat.cast_ofNat,budget_eq]

theorem uniform {D : Type} (τ : Actor Node D) (t : Tree Node) (ok : Board.Phase j t)
    (d : D) (n : ℕ) :
    |Entry.expected (Board.table j) i (bot j size i) τ t none d -
      Entry.net (Board.table j) i (bot j size i) τ n t none d| ≤
      (bound (index j size i) n : ℝ) := by
  rw [bound_eq]
  let w := proof j size i
  have lo : initial ≤ w.v := rise (Board.table j) i (Nat.zero_le (index j size i))
  have hi := fun s => (abs_le.mp ((sound j size i).inside s)).2
  exact w.partial_error (Board.pool j) τ (Board.certificate j) lo hi n
    (Board.short ok) none d trivial

open Filter Topology in
theorem decays :
    Tendsto (fun n => (bound (index j size i) n : ℝ)) atTop (𝓝 0) := by
  simp only [bound_eq]
  have h := (proof j size i).range (Board.pool j)
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one h.1 h.2).mul_const
      (2*(proof j size i).limit (Board.pool j))

#print axioms choices
#print axioms optimal
#print axioms uniform
#print axioms decays
end DoubleSix.Cash.Code.Rapid
