import DoubleSix.ToyPrices

/-! A three-stage stochastic game using the ordinary doubling cube.
We evaluate a particular A policy against all B choices. A offers
only at S, always takes, and uses the risky action at T precisely
when A owns and the stake does not yet win the match. A new game
starts with a fair draw of the first roller at S. -/
namespace DoubleSix.Toy
open Seat
noncomputable section

abbrev Grid := ℕ → Seat → ℝ
abbrev Award := Bool → ℕ → ℝ

def respond (m : ℕ) (free : Bool) (R : Grid) : Grid := fun s q =>
  if q.canB ∧ free ∧ s < m then min (R s q) (R (2*s) ba) else R s q

def swap (X : Grid) : Grid := fun s q => X s q.flip

def delay (m : ℕ) (free : Bool) (X : Grid) := respond m free (swap X)

def send (n m : ℕ) (free : Bool) (P : Award) (X : Grid) : Grid := fun s q =>
  if q.canA ∧ s < n ∧ 1 < m then min (P false s) (X (2*s) bb)
  else delay m free X s q

def mix (p a b : ℝ) := p*a+(1-p)*b

def choose (r : ℝ) (n : ℕ) (P : Award) (X : Grid) (s : ℕ) (q : Seat) :=
  if q.roller then
    min (mix (p r) (P true s) (P false s)) (mix (w r) (P false (3*s)) (X s q.flip))
  else if q = aa ∧ s < n then mix (w r) (P true (3*s)) (X s q.flip)
  else mix (p r) (P false s) (P true s)

def visit (r : ℝ) (n m : ℕ) (free : Bool) (P : Award) (X : Grid) : Grid :=
  send n m free P (respond m free (choose r n P X))

/-- With no remaining visits to the lottery a timeout costs A the match. -/
def rounds (r : ℝ) (n m : ℕ) (free : Bool) (P : Award) : ℕ → Grid
| 0 => fun _ _ => 0
| k+1 => delay m free (visit r n m free P (rounds r n m free P k))

def opening (r : ℝ) (n m : ℕ) (free : Bool) (P : Award) (k : ℕ) :=
  let u := visit r n m free P (rounds r n m free P k)
  (u 1 ac + u 1 bc)/2

def crawford (n m : ℕ) (spent : Bool) := !spent && (n == 1 || m == 1)

/-- Lower game with k+1 lotteries available per game, scaled by 32N.
The dummy price for zero points is never used. -/
def play (r : ℝ) (N k : ℕ) (n m : ℕ) (spent : Bool) : ℝ :=
  if _hn : n=0 then 32*N else if _hm : m=0 then 0 else
    let c := crawford n m spent
    let next := spent || c
    let prize : Award := fun b j =>
      if _h : 0 < j then
        if b then play r N k n (m-j) next
        else play r N k (n-j) m next
      else 0
    opening r n m (!c) prize k
termination_by n+m
decreasing_by all_goals omega

#print axioms play
end
end DoubleSix.Toy
