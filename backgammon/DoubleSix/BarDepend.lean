import DoubleSix.BarRank

/-! The new operator can only read lower ranks or later player-zero bar
rows. In particular two different blocks of the same rank are independent. -/
namespace DoubleSix.BarRank
open Rules Full Arena Transport Unlimited PassBlock
open Executable (terms)
open Bear (rolls)
noncomputable section

def Reads (k : ℕ) (x y : Node → ℝ) :=
  ∀ t, rank t < k ∨ (k < rank t ∧ seed t) → x t=y t

variable {x y : Node → ℝ} (j : Bool) {s : Node}

theorem endpoint (h : Reads (rank s) x y) {d : Roll} (hr : d ∈ rolls)
    (go : idle s.1.val d = false) (m : Plays s d) :
    pay _ x (next (terms (unitRoll j)) s s.2.2 d m) =
    pay _ y (next (terms (unitRoll j)) s s.2.2 d m) := by
  by_cases z : finished m.val.2.swap
  · simp only [next,z,dif_pos,pay,Sum.elim_inl,id]
  simp only [next,dif_neg z,pay,Sum.elim_inr]
  apply h
  rcases edge hr m.property go s.2.1 with a|⟨a,p,q⟩
  · exact .inl a
  exact .inr ⟨a,show (!s.2.1)=false by rw [p];rfl,q⟩

theorem checker (h : Reads (rank s) x y) {d : Roll} (hr : d ∈ rolls)
    (go : idle s.1.val d = false) : Dance.eval j x s d = Dance.eval j y s d := by
  let u := next (terms (unitRoll j)) s s.2.2 d
  rw [← one_mul (Dance.eval j y s d)]
  apply le_antisymm
  · exact tree_le s.2.1 _ _ u u (by norm_num : (0:ℝ) ≤ 1)
      (fun m => (endpoint j h hr go m).le.trans (one_mul _).ge) (Full.base s d) _
  exact tree_ge s.2.1 _ _ u u (by norm_num : (0:ℝ) ≤ 1)
    (fun m => (one_mul _).le.trans (endpoint j h hr go m).ge) (Full.base s d) _

theorem exit (h : Reads (rank s) x y) : moved j x s=moved j y s := by
  unfold moved
  congr 2
  apply List.map_congr_left
  intro d hd
  cases go : idle s.1.val d
  · simpa only [Bool.false_eq_true,if_false] using checker j h hd go
  rfl

theorem pair (b : Position) (h : Reads (number b.val false) x y) :
    answer (left j x b) (right j x b) = answer (left j y b) (right j y b) := by
  have a : left j x b=left j y b := by
    unfold left
    congr 1 <;> apply exit <;> exact h
  have c : right j x b=right j y b := by
    unfold right
    congr 1 <;> apply congrArg Neg.neg <;> apply exit <;> exact h
  rw [a,c]

theorem jump_reads (h : Reads (rank s) x y) : jump j x s = jump j y s := by
  rcases s with ⟨b,p,c⟩
  cases p
  · have a := pair j b h
    rcases c with _|(_|_) <;> simp only [jump,unpack,a]
  have a := pair j (turn b) h
  rcases c with _|(_|_) <;> simp only [jump,unpack,a]

#print axioms jump_reads
end
end DoubleSix.BarRank
