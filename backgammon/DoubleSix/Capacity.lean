import DoubleSix.Inverse
import DoubleSix.RankCount
import Mathlib.Data.Fintype.Card

/-! Necessary and sufficient capacity of a fixed-width static identifier.
This counts all live unlocked placements. The proof makes no assertion
about reachability or the size of an optimal policy description. -/
namespace DoubleSix.Static
open DoubleSix.Rules

theorem capacity {n d : ℕ} (key : Board → Fin d)
    (lossless : ∀ a b, live n a → live n b → key a = key b → Perm a b) :
    total n 24 (root n) ≤ d := by
  have ref : allLevels n (total n) := fun _ _ _ _ _ => rfl
  let R := Fin (total n 24 (root n))
  let c (i : R) := (unrank n (total n) i.val).getD ([],[])
  have ok (i : R) : live n (c i) ∧ rank n (total n) (c i) = i.val := by
    obtain ⟨b,e,h,r⟩ := backward ref i.isLt
    change live n ((unrank n (total n) i.val).getD ([],[])) ∧
      rank n (total n) ((unrank n (total n) i.val).getD ([],[])) = i.val
    rw [e]
    exact ⟨h,r⟩
  have one : Function.Injective (fun i : R => key (c i)) := by
    intro i j e
    have a := (ok i).1
    have b := (ok j).1
    have r := (injective ref a b).mpr (lossless _ _ a b e)
    exact Fin.ext ((ok i).2.symm.trans (r.trans (ok j).2))
  have le := Fintype.card_le_of_injective _ one
  simpa only [R,Fintype.card_fin] using le

theorem no64 (key : Board → Fin (2^64)) :
    ¬(∀ a b, live 15 a → live 15 b → key a = key b → Perm a b) :=
  fun h => Nat.not_le_of_gt bits.1 (capacity key h)

theorem fits65 {w : Table} (h : allLevels 15 w) {b : Board} (m : live 15 b) :
    rank 15 w b < 2^65 := Nat.lt_of_lt_of_le (forward h m).1 bits.2

#print axioms no64
#print axioms fits65
end DoubleSix.Static
