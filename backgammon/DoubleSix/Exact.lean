import DoubleSix.Rational
import DoubleSix.Enumerate

/-! Exact whole-arena algorithms for bounded rewards, including matches by
recursion on total remaining score. Proofs supply termination witnesses.
These are theoretical algorithms, not practical full tablebase builders. -/
namespace DoubleSix.Exact
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Full
open DoubleSix.Executable DoubleSix.Enumerate

variable {k : ℕ} (r : Rewards (Capped k)) (size : Fifteen)

theorem succeeds : ∃ n, verify r size (fromCode (domain size k) n) = true := by
  obtain ⟨f,h⟩ := Rational.rational_vector r
  exact complete r size f h

def certificate : ℕ := Nat.find (succeeds r size)

def solve : Vector (Capped k) := fromCode (domain size k) (certificate r size)

theorem accepts : verify r size (solve r size) = true :=
  Nat.find_spec (succeeds r size)

theorem solve_correct : embed (solve r size) = value _ (game (terms r)) :=
  sound r size _ (accepts r size)

theorem money_exact (k : ℕ) (j : Bool) :
    embed (solve (cash k j) size) = value _ (game (money k j)) := by
  rw [solve_correct,cash_terms]

def onFirst (d : Roll) : ℚ :=
  let s : State (Capped k) := (initial,decide (d.1 < d.2),none)
  after r (solve r size) s none (checker r (solve r size) s none d)

def opening : ℚ := (Cube.opening.map (onFirst r size)).sum / 30

theorem first_correct (d : Roll) :
    (onFirst r size d : ℝ) = first (terms r) d := by
  unfold onFirst first
  dsimp only
  rw [checker_correct,solve_correct]

theorem opening_correct : (opening r size : ℝ) = openingValue (terms r) := by
  unfold opening openingValue
  rw [Rat.cast_div,Rat.cast_ofNat,sum_rat _ _ _ (first_correct r size)]

def matchTerms (k : ℕ) (s : Cube.Score) (award : Bool → ℕ → ℚ) : Rewards (Capped k) where
  canOffer t c := eligible t c && decide (¬Cube.crawford s ∧ Cube.stake (decode c) < s.away t)
  accepted := accept
  pass t c := award t (Cube.stake (decode c))
  win t c l := award t (Cube.stake (decode c) * Cube.factor l false (decode c))

theorem match_coe (k : ℕ) (s : Cube.Score) (award : Bool → ℕ → ℚ) :
    terms (matchTerms k s award) = matchLayer k s (fun t n => ↑(award t n)) := rfl

def freshGame (size : Fifteen) (k : ℕ) (s : Cube.Score) : ℚ :=
  opening (matchTerms k s (fun t n =>
    if _h : n=0 then 0 else if _w : s.away t ≤ n then if t then -1 else 1
    else freshGame size k (Cube.nextScore s t n))) size
termination_by Cube.remaining s
decreasing_by
  exact Cube.award_reduces t (by omega) (by omega)

theorem fresh_correct (k : ℕ) : (fun s => (freshGame size k s : ℝ)) = fresh k := by
  apply score_unique
  funext s
  conv => rhs; rw [freshGame]
  rw [opening_correct,match_coe]
  unfold openingOp settle sign
  congr 2
  funext t n
  by_cases z : n = 0
  · simp [z]
  by_cases w : s.away t ≤ n
  · cases t <;> simp [z,w]
  · simp [z,w]

def award (k : ℕ) (s : Cube.Score) (t : Bool) (points : ℕ) : ℚ :=
  if points=0 then 0 else if s.away t ≤ points then (if t then -1 else 1)
  else freshGame size k (Cube.nextScore s t points)

def matchSolve (k : ℕ) (s : Cube.Score) :=
  solve (matchTerms k s (award size k s)) size

theorem award_correct (k : ℕ) (s : Cube.Score) :
    (fun t n => (award size k s t n : ℝ)) = settle (fresh k) s := by
  funext t n
  unfold award settle sign
  have h := congrFun (fresh_correct size k) (Cube.nextScore s t n)
  by_cases z : n = 0
  · simp [z]
  by_cases w : s.away t ≤ n
  · cases t <;> simp [z,w]
  · simpa [z,w] using h

/-- For length L, Full.sufficient proves the exponent ceiling L removes no
permitted offer at scores bounded by L. -/
theorem match_exact (L : ℕ) (s : Cube.Score) :
    embed (matchSolve size L s) = matchValue L s := by
  unfold matchSolve matchValue
  rw [solve_correct,match_coe,award_correct]

def start (L : ℕ) : ℚ := freshGame size L ⟨fun _ => L,false⟩

theorem start_exact (L : ℕ) : (start size L : ℝ) = startValue L :=
  congrFun (fresh_correct size L) ⟨fun _ => L,false⟩

#print axioms money_exact
#print axioms match_exact
#print axioms start_exact
end DoubleSix.Exact
