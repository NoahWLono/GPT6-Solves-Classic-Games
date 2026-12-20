import DoubleSix.LastInput
import DoubleSix.Bear

namespace DoubleSix.Last
open DoubleSix.Bear (rolls)

abbrev Pair := Nat × Nat

def weight (s : Pair) : Nat :=
  if 4 < s.1 ∧ s.1 ≤ 25 ∧ 0 < s.2 ∧ s.2 ≤ 25 ∧ s.1 + s.2 ≠ 25
  then (line s.1 / 6^(s.2-1)) % 6 else 0

def finish (p q : Nat) : List Nat → Pair
| [] => (q,p)
| d::ds =>
  if d < p then finish (p-d) (if q=25-(p-d) then 25 else q) ds
  else (0,0)

def order (d e : Nat) := if d=e then [d,d,d,d] else [d,e]

/-- Return a continuing positive-weight successor, or a zero-weight
sentinel. A 1-1 roll is always reserved and not counted as continuation. -/
def selected (s r : Pair) : Pair :=
  if r = (1,1) then (0,0)
  else
    let a := finish s.1 s.2 (order r.1 r.2)
    let b := finish s.1 s.2 (order r.2 r.1)
    if weight a < weight b then b else a

theorem good {s} (h : 0 < weight s) :
    4 < s.1 ∧ s.1 ≤ 25 ∧ 0 < s.2 ∧ s.2 ≤ 25 ∧ s.1 + s.2 ≠ 25 := by
  unfold weight at h
  split at h
  · assumption
  · contradiction

end DoubleSix.Last
