import DoubleSix.RateOracle

/-! One list of successful rational tests is enough for every ray.
At integer arguments the finite support function is a natural
number times a single logarithm. -/
namespace DoubleSix.MatchRate
open DoubleSix.Surface Real
open DoubleSix.Enumerate (Fifteen)

def peak (n m : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (i,j)::l => max (i*n-j*m) (peak n m l)
def estimate (size : Fifteen) (k n m : ℕ) := peak n m (certifiedList size k)

variable {k n m i j : ℕ} {l : List (ℕ × ℕ)}

theorem below_peak (mem : (i,j) ∈ l) (n m : ℕ) : i*n-j*m ≤ peak n m l := by
  induction l with
  | nil => simp at mem
  | cons a l ih =>
    obtain ⟨s,t⟩ := a
    rw [peak]
    rcases List.mem_cons.mp mem with eq|rest
    · cases eq
      exact le_max_left _ _
    exact (ih rest).trans (le_max_right _ _)

theorem peak_choice (n m : ℕ) (l : List (ℕ × ℕ)) :
    peak n m l = 0 ∨ ∃ i j : ℕ, (i,j) ∈ l ∧ j*m ≤ i*n ∧ peak n m l = i*n-j*m := by
  induction l with
  | nil => exact Or.inl rfl
  | cons a l ih =>
    obtain ⟨s,t⟩ := a
    rw [peak]
    rcases le_or_gt (s*n-t*m) (peak n m l) with le|gt
    · rw [max_eq_right le]
      rcases ih with z|⟨i,j,mem,lo,eq⟩
      · exact Or.inl z
      exact Or.inr ⟨i,j,List.mem_cons_of_mem _ mem,lo,eq⟩
    exact Or.inr ⟨s,t,List.mem_cons_self,by omega,max_eq_left gt.le⟩

theorem size_bound (size : Fifteen) (k n m : ℕ) : estimate size k n m ≤ k*n := by
  unfold estimate
  rcases peak_choice n m (certifiedList size k) with z|⟨i,j,mem,_,eq⟩
  · exact z.le.trans (Nat.zero_le _)
  rw [eq]
  exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ ((certifiedList_iff _ _ _ _).mp mem).2.1)

theorem exact_mesh (size : Fifteen) (kp : 0 < k) (n m : ℕ) :
    approx (grid kp) n m = estimate size k n m * log (baseQ k) := by
  let mesh := grid kp
  have p := (log_pos mesh.base).le
  have floor : 0 ≤ approx mesh n m := nn mesh.familyOf (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  apply le_antisymm
  · apply maximal
    intro a b ok
    rcases ok with ⟨rfl,rfl⟩|⟨i,j,member',rfl,rfl⟩
    · simp only [line,zero_mul,sub_zero]
      exact mul_nonneg (Nat.cast_nonneg _) p
    have le : i*n-j*m ≤ estimate size k n m :=
      below_peak ((certifiedList_iff _ _ _ _).mpr member') n m
    have cap : (i:ℝ)*n ≤ estimate size k n m + (j:ℝ)*m := by
      exact_mod_cast (Nat.sub_le_iff_le_add.mp le)
    unfold line
    linarith only [mul_le_mul_of_nonneg_right cap p]
  unfold estimate
  rcases peak_choice n m (certifiedList size k) with z|⟨i,j,mem,lo,eq⟩
  · rw [z,Nat.cast_zero,zero_mul]
    exact floor
  have accept : mesh.familyOf.accepts (i*log (baseQ k)) (j*log (baseQ k)) :=
    Or.inr ⟨i,j,(certifiedList_iff _ _ _ _).mp mem,rfl,rfl⟩
  rw [eq,Nat.cast_sub lo,Nat.cast_mul,Nat.cast_mul]
  refine le_trans ?_ ((face accept).price _ _ (Nat.cast_nonneg n) (Nat.cast_nonneg m))
  unfold line
  exact le_of_eq (by ring)

#print axioms exact_mesh
#print axioms size_bound
end DoubleSix.MatchRate
