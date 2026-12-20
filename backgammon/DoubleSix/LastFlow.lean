import DoubleSix.LastMatrix
namespace DoubleSix.Last
open DoubleSix.Bear (rolls)
theorem subeigen (s : Pair) : 18 * weight s ≤ mass s := by
  by_cases h : 0 < weight s
  · obtain ⟨_,p,_,q,_⟩ := good h
    have x := List.all_eq_true.mp matrix s.1 (List.mem_range.mpr (Nat.lt_succ_of_le p))
    have z := List.all_eq_true.mp x s.2 (List.mem_range.mpr (Nat.lt_succ_of_le q))
    simp only [Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at z
    exact z.resolve_left (Nat.ne_of_gt h)
  · have zero : weight s = 0 := by omega
    simp [zero]

#print axioms subeigen
end DoubleSix.Last

namespace DoubleSix.Last
open DoubleSix.Bear (rolls)

/-- The number of ordered n-roll strings on which play is still on
the designated support and the reserved roll has not occurred. -/
def count : Nat → Pair → Nat
| 0, s => if weight s = 0 then 0 else 1
| n+1, s => if weight s = 0 then 0 else (rolls.map (fun r => count n (selected s r))).sum

theorem distribute (m : Nat) (l : List Pair) (f : Pair → Nat) :
    m * (l.map f).sum = (l.map fun r => m * f r).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,Nat.mul_add,ih]

theorem compareSums (l : List Pair) (f g : Pair → Nat) (h : ∀ r, f r ≤ g r) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a) ih

theorem growth (n : Nat) (s : Pair) :
    18^n * weight s ≤ 5 * count n s := by
  induction n generalizing s with
  | zero =>
    have le : weight s < 6 := by
      unfold weight
      split
      · exact Nat.mod_lt _ (by decide)
      · decide
    rw [count,Nat.pow_zero,Nat.one_mul]
    split <;> omega
  | succ n ih =>
    by_cases h : weight s=0
    · simp [h]
    rw [count,if_neg h,Nat.pow_succ,Nat.mul_assoc]
    refine Nat.le_trans (Nat.mul_le_mul_left _ (subeigen s)) ?_
    unfold mass
    rw [distribute,distribute]
    apply compareSums
    exact fun r => ih _

#print axioms growth
end DoubleSix.Last
