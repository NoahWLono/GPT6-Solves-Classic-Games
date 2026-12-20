import DoubleSix.FoldRestore

/-! Relate the biased absolute payoff recurrence to the subtractive
form used when recovering the final column from the last two columns. -/
namespace DoubleSix.Fold
open DoubleSix.Rules
open DoubleSix.Bear (rolls)
open DoubleSix.Factor (Price solve optimal)

variable {b : Board} {v : Price} {n c : Nat} {r : Roll} {up : Bool}

def reply (c : Nat) (v : Price) (b : Board) (r : Roll) :=
  v (solve (face c v) b r.1 r.2).2.swap

def Bound (n c : Nat) (v : Price) := ∀ z, Valid n z → v z ≤ 2*c

theorem least (a : Bound n c v) (valid : Valid n b) :
    reply c v b r ≤ 2*c ∧ ∀ y ∈ moves b r.1 r.2, reply c v b r ≤ v y.2.swap := by
  obtain ⟨h,q⟩ := optimal (face c v) b r.1 r.2
  have t := a _ (valid_swap (turn_valid valid h))
  refine ⟨t,?_⟩
  intro y e
  have g := q y e
  change 2*c - v y.2.swap ≤ 2*c - reply c v b r at g
  change reply c v b r ≤ 2*c at t
  omega

theorem balance (a : Bound n c v) (valid : Valid n b) (l : List Roll) :
    (l.map (roll c v b)).sum + (l.map (reply c v b)).sum = l.length * (2*c) := by
  induction l with
  | nil => simp
  | cons r l ih =>
    have h := (least (r:=r) a valid).1
    have q : roll c v b r = 2*c - reply c v b r := rfl
    simp only [List.map_cons,List.sum_cons,List.length_cons,q]
    rw [Nat.succ_mul l.length]
    omega

theorem subtractive (a : Bound n c v) (valid : Valid n b) :
    step c up v b =
      (72*c - (rolls.map (reply c v b)).sum + if up then 35 else 0)/36 := by
  have t := balance a valid rolls
  rw [Bear.mass.1] at t
  have s : (rolls.map (roll c v b)).sum = 72*c - (rolls.map (reply c v b)).sum :=
    by omega
  rw [step,s]

/-- If the width column fits, decoding from the actual unsigned byte
value is lossless. Data at terminals and seeds are supplied separately. -/
def bytes (c : Nat) (up : Bool) (v : Price) (b : Board) : UInt8 :=
  (gap c up v b).toUInt8

theorem byte_correct (w : ∀ z, Valid n z → ¬load z → gap c up v z ≤ 255) (a : Ordered n c up v)
    (valid : Valid n b) :
    decode c up (store v) (fun z => (bytes c up v z).toNat) b = v b := by
  apply recover_from (fun _ _ h => if_pos h) _ a valid (.inr (Nat.lt_succ_self _))
  intro z hz u
  simp [bytes,Nat.mod_eq_of_lt (Nat.lt_succ_of_le (w z hz u))]

#print axioms subtractive
#print axioms byte_correct
end DoubleSix.Fold
