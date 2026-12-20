import DoubleSix.CashExponential

/-! Convert a uniform survival bound into an explicit initial budget,
without computing any state maxima. -/
namespace DoubleSix.Cash
noncomputable section
variable {S : Type} {G : Game S} {i : Bool} {a : S → ℝ} {n : ℕ} {r : ℝ}

theorem risk_le {x : S → ℝ} {c : ℝ} (p : 0 ≤ c) (b : ∀ s, x s ≤ c) (t : Tree S) :
    risk x t ≤ c := by
  induction t with
  | pay _ => exact p
  | next _ => exact b _
  | fork _ _ _ l u => exact max_le l u
  | toss d _ _ l u => exact d.upper l u
  | raise t h =>
    change 1 * risk x t ≤ c
    rw [one_mul]
    exact h

theorem wait_le (G : Game S) (n : ℕ) (s : S) : waitCost G n s ≤ n := by
  induction n generalizing s with
  | zero => simp [waitCost]
  | succ n ih =>
    rw [waitCost,Nat.cast_succ,add_comm]
    exact add_le_add_left (risk_le (Nat.cast_nonneg _) ih _) _

def explicitClock (p : r < 1) (endure : ∀ s, survive G n s ≤ r) : Clock G := by
  have pos := sub_pos.mpr p
  let b := (1-r)⁻¹
  have bp : 0 < b := inv_pos.mpr pos
  refine ⟨fun s => b * waitCost G n s, fun s => mul_nonneg bp.le (wait_pos G n s),?_⟩
  intro s
  have u : 1 + risk (waitCost G n) (G s) ≤ waitCost G n s + r :=
    (wait_step G n s).trans (add_le_add le_rfl (endure s))
  have idn : b*(1-r) = 1 := inv_mul_cancel₀ pos.ne'
  rw [risk_mul bp.le]
  change 1 + b * risk (waitCost G n) (G s) ≤ b * waitCost G n s
  rw [← idn,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [u]) bp.le

def startBudget (n : ℕ) (r : ℝ) := 3+3*((1-r)⁻¹*n)
def explicitFund (p : r < 1) (endure : ∀ s, survive G n s ≤ r) : Funds G := by
  have pos : 0 < (1-r)⁻¹ := inv_pos.mpr (sub_pos.mpr p)
  refine ⟨explicitClock p endure,startBudget n r,?_,?_⟩
  · exact le_add_of_nonneg_right (by positivity)
  · intro s
    exact add_le_add_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (wait_le G n s) pos.le) (by norm_num : (0:ℝ) ≤ 3)) 3

theorem Funds.formula (f : Funds G) (k : ℕ) :
    f.amount k = (f.bound+1)*2^k - 1 := by
  induction k with
  | zero => simp [Funds.amount]
  | succ k ih => rw [Funds.amount,ih,pow_succ];ring

theorem Witness.limit_eq (w : Witness G i a) (f : Funds G) :
    w.limit f = ((f.bound+1)*2^(w.n+1)-1) * max 1 (7/w.d) := by
  have ep := f.formula (w.n+1)
  rw [← ep,mul_max_of_nonneg _ _ (by linarith [f.size (w.n+1)] : 0 ≤ f.amount (w.n+1)),
    mul_one,Witness.limit,Witness.rate,Funds.amount]
  congr 1
  ring

#print axioms explicitFund
#print axioms Witness.limit_eq
end
end DoubleSix.Cash
