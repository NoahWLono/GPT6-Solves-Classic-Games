import DoubleSix.HomeSpan
import DoubleSix.HomeMoves

/-! End-to-end assembly of any checked blocks. -/
namespace DoubleSix.Endgame.Steps
open DoubleSix.Full

variable (w : Steps) (b q : Nat) (col : Nat → Nat)

def segment (lo n : Nat) :=
  ∀ i < n, w.local_check (lo+i) ∧ (0 < lo+i → (w.sheet b q col).Flat (lo+i))

instance (lo n : Nat) : Decidable (w.segment b q col lo n) := by unfold segment; infer_instance

variable {w b q col} {a n t p : Nat}

theorem segment.append (f : w.segment b q col a n) (g : w.segment b q col (a+n) t) :
    w.segment b q col a (n+t) := by
  intro i hi
  by_cases x : i < n
  · exact f i x
  have z := g (i-n) (by omega)
  rwa [show a+n+(i-n)=a+i by omega] at z

theorem rows (all : w.segment b q col 0 (w.n+1)) (checked : (w.sheet b q col).Columns) :
    (w.sheet b q col).book.segment 0 (w.sheet b q col).book.count := by
  have yes : ∀ i < w.n+1, w.local_check i ∧ (0 < i → (w.sheet b q col).Flat i) := by
    simpa only [segment,Nat.zero_add] using all
  intro i hi
  rw [Nat.zero_add]
  exact Sheet.row checked (legal (fun t ht => (yes t ht).1) hi) hi (yes i hi).2

theorem certified (all : w.segment b q col 0 (w.n+1)) (checked : (w.sheet b q col).Columns)
    (covered : w.Reach n) (small : n < 15) {e : Nat} (cube : 0 < e) (v : Position)
    (x : Home n v.val.1) (y : Home n v.val.2) :
    ∃ i j, (w.sheet b q col).book.known i j ∧ At w.chart v i j ∧
      (w.sheet b q col).book.ResultAt cube v i j := by
  exact Book.all_pairs (rows all checked) (Nat.mul_pos (by decide : 0 < 36) checked.1)
    (spans covered b q col) cube v x y (Home.both x y small)

#print axioms certified
end DoubleSix.Endgame.Steps
