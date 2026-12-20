import DoubleSix.UniformStep

/-! The same point on the strip bound works for all cap exponents.
The loss slope costs only the logarithm of the reciprocal resolution. -/
namespace DoubleSix.CapRate
open DoubleSix.Surface DoubleSix.Exponential DoubleSix.Contest
open DoubleSix.Boundary DoubleSix.Series Real
noncomputable section

variable {ε t a b : ℝ} {k n m : ℕ}

theorem common_edge (rt : Root H t) (ep : 0 < ε) :
    ∃ a b, (∀ k, (family k).accepts a b) ∧ log t ≤ a+ε ∧
      b ≤ -log (1-exp (-ε)) := by
  by_cases small : log t ≤ ε
  · refine ⟨0,0,fun k => (family k).flat,by simpa using small,?_⟩
    exact neg_nonneg.mpr (log_nonpos (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith)))
      (sub_le_self _ (exp_pos _).le))
  have hi := lt_of_not_ge small
  let a := log t - ε
  have one : 1 < exp a := one_lt_exp_iff.mpr (sub_pos.mpr hi)
  have eq : exp a/t = exp (-ε) := by
    unfold a
    rw [sub_eq_add_neg,exp_add,exp_log (zero_lt_one.trans_le rt.1),mul_comm,
      mul_div_cancel_right₀ _ (zero_lt_one.trans_le rt.1).ne']
  have lt : exp a < t := by
    rw [← exp_log (zero_lt_one.trans_le rt.1),exp_lt_exp]
    exact sub_lt_self _ ep
  refine ⟨a,-log (1-exp a/t),?_,by unfold a;linarith,by rw [eq]⟩
  intro k
  have ok := near k rt one lt
  refine Or.inr ?_
  rw [neg_neg,exp_log ok.loss]
  exact ok

theorem edge_size (ep : 0 < ε) (small : ε ≤ 1) :
    -log (1-exp (-ε)) ≤ log 2 - log ε := by
  have z : 0 < exp ε := exp_pos _
  have r : ε/2 ≤ 1-exp (-ε) := by
    rw [exp_neg,← one_div,le_sub_comm,div_le_iff₀ z]
    nlinarith [mul_nonneg (show 0 ≤ 1-ε/2 by linarith) (sub_nonneg.mpr (add_one_le_exp ε)),
      mul_nonneg ep.le (sub_nonneg.mpr small)]
  have s := log_le_log (by positivity) r
  rw [log_div ep.ne' (by norm_num)] at s
  linarith

theorem leading (hk : 0 < k) (le : n ≤ m) : cost k n m ≤ log 2 := by
  have room : 1/2 ≤ F k n m := by
    by_cases z : n=0
    · norm_num [z,F]
    exact Contest.ahead hk (Nat.pos_of_ne_zero z) le
  have c := log_le_log (by norm_num) room
  rw [log_div one_ne_zero (by norm_num),log_one] at c
  unfold cost
  linarith only [c]

#print axioms common_edge
#print axioms edge_size
end
end DoubleSix.CapRate
