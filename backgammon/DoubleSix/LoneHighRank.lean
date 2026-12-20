import DoubleSix.LoneRank
import DoubleSix.LoneHigh

/-! The same two facets control both signs of an unsigned high-price
adjustment. Cross products avoid division. -/
namespace DoubleSix.Lone

def drift (z y : Nat) :=
  let x := code LoneHigh.table (chosenY z y) z
  let v := code LoneHigh.table (rivalY z y) z
  x-v+(v-x)

def det := single 6 13 * ordinary 7 17 - ordinary 6 13 * single 7 17
def leftMult (z y : Nat) := single z y * ordinary 7 17 - ordinary z y * single 7 17
def rightMult (z y : Nat) := single 6 13 * ordinary z y - ordinary 6 13 * single z y
def DriftBound (z y : Nat) :=
  det * drift z y ≤ leftMult z y * drift 6 13 + rightMult z y * drift 7 17

instance (z y : Nat) : Decidable (DriftBound z y) := by unfold DriftBound; infer_instance

theorem determinant : 0 < det := by decide +kernel

def driftCheck := (List.range 23).all fun z => (List.range 25).all fun y =>
  if Comparison z y then decide (DriftBound z y) else true

set_option maxHeartbeats 1200000 in
theorem support : driftCheck = true := by decide +kernel

theorem bounded {z y : Nat} (c : Comparison z y) : DriftBound z y := by
  have m : z ∈ List.range 23 := List.mem_range.mpr (Nat.lt_succ_of_le c.2.1)
  have b : y ∈ List.range 25 := List.mem_range.mpr (by unfold Comparison at c; omega)
  have h := List.all_eq_true.mp (List.all_eq_true.mp support z m) y b
  simpa only [if_pos c,decide_eq_true_eq] using h

#print axioms bounded
end DoubleSix.Lone
