import DoubleSix.LonePreferred
import DoubleSix.LoneFirst
import DoubleSix.LoneLast

/-! Exact comparison of all optional hits. Earlier and later refers
to the mover's distance from home. Two comparisons suffice for every
linear combination of the two payoff schedules. -/
namespace DoubleSix.Lone

def chosenY (z y : Nat) := if 6<z then 25 else y
def rivalY (z y : Nat) := if 6<z then y else 25
def gain (t : Chart) (z y : Nat) :=
  code t (rivalY z y) z - code t (chosenY z y) z
def single := gain LoneLast.table
def ordinary := gain LoneFirst.table

instance (z y : Nat) : Decidable (Comparison z y) := by unfold Comparison; infer_instance

def Ranked (z y : Nat) : Prop :=
  0 < single z y ∧ 0 < ordinary z y ∧
  ordinary 6 13 * single z y ≤ ordinary z y * single 6 13 ∧
  ordinary z y * single 7 17 ≤ ordinary 7 17 * single z y

instance (z y : Nat) : Decidable (Ranked z y) := by unfold Ranked; infer_instance

def rankCheck := (List.range 23).all fun z => (List.range 25).all fun y =>
  if Comparison z y then decide (Ranked z y) else true

theorem ranks : rankCheck = true := by decide +kernel

theorem ranked {z y : Nat} (c : Comparison z y) : Ranked z y := by
  have m : z ∈ List.range 23 := List.mem_range.mpr (Nat.lt_succ_of_le c.2.1)
  have b : y ∈ List.range 25 := List.mem_range.mpr (by unfold Comparison at c; omega)
  have w := List.all_eq_true.mp (List.all_eq_true.mp ranks z m) y b
  simpa only [if_pos c,decide_eq_true_eq] using w

#print axioms ranks
#print axioms ranked
end DoubleSix.Lone
