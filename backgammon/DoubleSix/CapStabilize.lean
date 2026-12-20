import DoubleSix.CapDecay

/-! All slopes agree exactly outside a shrinking strip at zero
exponential price. In particular each strictly positive rate
stabilizes at a finite symmetric cap. -/
namespace DoubleSix.CapRate
open DoubleSix.Surface DoubleSix.Exponential Real Filter Topology
noncomputable section

variable {h k : ℕ} {x y a b ε : ℝ}

theorem coincide (big : Big (exp ε) h) (ep : 0 < ε) (inc : h < k) (gain : ε ≤ a) :
    (family k).accepts a b ↔ MatchRate.family.accepts a b := by
  have z := ep.trans_le gain
  have size := big.mono (exp_le_exp.mpr gain)
  constructor
  · rintro (⟨rfl,_⟩|test)
    · exact (lt_irrefl _ z).elim
    exact Or.inr ⟨test.gain,test.loss,test.small,h,by
      rw [← stable size test.loss.le test.small inc];exact test.proof⟩
  rintro (⟨rfl,_⟩|test)
  · exact (lt_irrefl _ z).elim
  exact Or.inr ⟨test.gain,test.loss,test.small,by
    rw [stable size test.loss.le test.small inc]
    exact (size.check test.gain test.loss test.small).mp test⟩

theorem ruled (f g : Family) (px : 0 ≤ x) (py : 0 ≤ y)
    (same : ∀ a b, ε ≤ a → f.accepts a b → g.accepts a b) :
    support f x y ≤ max (ε*x) (support g x y) := by
  apply maximal
  intro a b ok
  rcases le_total ε a with h|h
  · exact ((face (same _ _ h ok)).price x y px py).trans (le_max_right _ _)
  exact (sub_le_self _ (mul_nonneg (f.box ok).2.2 py)).trans
    ((mul_le_mul_of_nonneg_right h px).trans (le_max_left _ _))

theorem clipped (big : Big (exp ε) h) (ep : 0 < ε) (inc : h < k)
    (px : 0 ≤ x) (py : 0 ≤ y) :
    max (ε*x) (rate k x y) = max (ε*x) (MatchRate.rate x y) := by
  apply le_antisymm
  · exact max_le (le_max_left _ _) (ruled (family k) MatchRate.family px py
      (fun _ _ p => (coincide big ep inc p).mp))
  exact max_le (le_max_left _ _) (ruled MatchRate.family (family k) px py
    (fun _ _ p => (coincide big ep inc p).mpr))

theorem freezes (big : Big (exp ε) h) (ep : 0 < ε) (inc : h < k)
    (px : 0 ≤ x) (py : 0 ≤ y)
    (high : ε*x < MatchRate.rate x y ∨ ε*x < rate k x y) :
    rate k x y = MatchRate.rate x y := by
  have c := clipped big ep inc px py
  rcases high with u|u
  · rw [max_eq_right u.le] at c
    have p : ε*x < max (ε*x) (rate k x y) := c.symm ▸ u
    rw [max_eq_right (lt_of_not_ge (fun a => not_lt_of_ge (max_le le_rfl a) p)).le] at c
    exact c
  rw [max_eq_right u.le] at c
  have p : ε*x < max (ε*x) (MatchRate.rate x y) := c ▸ u
  rw [max_eq_right (lt_of_not_ge (fun a => not_lt_of_ge (max_le le_rfl a) p)).le] at c
  exact c

theorem eventual (px : 0 ≤ x) (py : 0 ≤ y) (high : 0 < MatchRate.rate x y) :
    ∀ᶠ k : ℕ in atTop, rate k x y = MatchRate.rate x y := by
  obtain ⟨ε,p,_,cost⟩ := MatchRate.tiny px high
  obtain ⟨h,big⟩ := enough (one_lt_exp_iff.mpr p)
  filter_upwards [eventually_gt_atTop h] with k inc
  exact freezes big p inc px py (Or.inl (by linarith))

theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℕ, 0 < h → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
        |rate (h+1) x y - MatchRate.rate x y| ≤ C/2^h*x ∧
        (C/2^h*x < MatchRate.rate x y ∨ C/2^h*x < rate (h+1) x y →
          rate (h+1) x y = MatchRate.rate x y) := by
  obtain ⟨m,big⟩ := enough (one_lt_exp_iff.mpr zero_lt_one)
  let C := (2:ℝ)^m
  have pc : 0 < C := by unfold C; positivity
  refine ⟨C,pc,?_⟩
  intro h hp x y px py
  have p : 0 < C/2^h := by positivity
  have eq : exp (C/2^h)^(2^h:ℕ) = exp 1^(2^m:ℕ) := by
    rw [← exp_nat_mul,← exp_nat_mul]
    push_cast
    congr 1
    rw [mul_div_cancel₀ _ (by positivity),mul_one]
  have b : Big (exp (C/2^h)) h := by
    refine ⟨hp,one_le_exp_iff.mpr p.le,?_,?_⟩
    · rw [eq];exact big.large
    rw [eq];exact big.guarantee
  have r := freezes b p (Nat.lt_succ_self h) px py
  refine ⟨?_,r⟩
  by_cases high : C/2^h*x < MatchRate.rate x y ∨ C/2^h*x < rate (h+1) x y
  · rw [r high,sub_self,abs_zero]
    exact mul_nonneg p.le px
  push_neg at high
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ (nn MatchRate.family px py)).trans high.2,
    (sub_le_self _ (nn (family _) px py)).trans high.1⟩

#print axioms eventual
#print axioms uniform
end
end DoubleSix.CapRate
