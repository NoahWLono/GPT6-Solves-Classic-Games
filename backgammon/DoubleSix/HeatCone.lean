import DoubleSix.HeatChord
import DoubleSix.HeatBound

/-! Interior comparison with exponential test functions. An edge
bound is required only where the opponent's distance is small. -/
namespace DoubleSix.Heat
open DoubleSix.Full DoubleSix.Contest DoubleSix.Cell DoubleSix.Coordinate
noncomputable section
variable {k n m j : ℕ} {a b C : ℝ}

def Cost (k : ℕ) (a b C : ℝ) (n m : ℕ) :=
  F k n m * (a^n*b^m) ≤ C

theorem exponential_step (pa : 1 ≤ a) (pb : 0 ≤ b) (pc : 0 ≤ C)
    (data : a^(D k)+b^(D k) ≤ 2) (hn : D k < n) (hm : D k < m)
    (win : ∀ i, 0 < i → i ≤ D k → Cost k a b C (n-i) m)
    (loss : ∀ i, 0 < i → i ≤ D k → Cost k a b C n (m-i)) :
    Cost k a b C n m := by
  have ap := zero_le_one.trans pa
  let l : Units := ⟨a^n*b^m,0,by positivity⟩
  let r : Units := ⟨C,0,pc⟩
  have cmp : l.eval (H k (child k n m)) ≤ r.eval (H k (exponential a b)) := by
    rw [← affine,← affine]
    refine mono fun p i ip id => ?_
    cases p
    · change a^n*b^m*F k (n-i) m + 0 ≤ C*a^i+0
      have h := mul_le_mul_of_nonneg_right (win i ip id) (pow_nonneg ap i)
      rw [show a^n = a^(n-i)*a^i by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
      linarith only [h]
    change a^n*b^m*F k n (m-i) + 0 ≤ C*b^i+0
    have h := mul_le_mul_of_nonneg_right (loss i ip id) (pow_nonneg pb i)
    rw [show b^m = b^(m-i)*b^i by rw [← pow_add,Nat.sub_add_cancel (by omega)]]
    linarith only [h]
  rw [← dynamic k hn hm] at cmp
  have final := cmp.trans (r.mono (harmless pa pb data))
  change a^n*b^m*F k n m+0 ≤ C*1+0 at final
  unfold Cost
  linarith only [final]

theorem propagated (pa : 1 ≤ a) (pb : 0 ≤ b) (low : b ≤ 1) (pc : a^(D k) ≤ C)
    (data : a^(D k)+b^(D k) ≤ 2)
    (edge : ∀ n m, 0 < n → 0 < m → m ≤ D k → Cost k a b C n m)
    (hn : 0 < n) (hm : 0 < m) : Cost k a b C n m := by
  have ap := zero_le_one.trans pa
  suffices aux : ∀ s n m, n+m < s → 0 < n → 0 < m → Cost k a b C n m from
    aux _ n m (Nat.lt_succ_self _) hn hm
  intro s
  induction s with
  | zero => intros; omega
  | succ s ih =>
    intro x y t px py
    by_cases e : y ≤ D k
    · exact edge x y px py e
    by_cases f : x ≤ D k
    · have u := interval k px py
      unfold Cost
      exact le_trans (mul_le_of_le_one_left (by positivity) u.2)
        ((mul_le_of_le_one_right (pow_nonneg ap x) (pow_le_one₀ pb low)).trans
          ((pow_le_pow_right₀ pa f).trans pc))
    refine exponential_step pa pb ((pow_nonneg ap _).trans pc) data (by omega) (by omega) ?_ ?_
    · exact fun i ip di => ih _ _ (by omega) (by omega) py
    exact fun i ip di => ih _ _ (by omega) px (by omega)

#print axioms propagated
end
end DoubleSix.Heat
