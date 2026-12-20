import DoubleSix.StakeChain
import DoubleSix.StakeBound

/-! The smaller root of 40R² - 176R + 145 is
11/5 - 9√6/20. Any larger rational ratio admits a finite plan. -/
namespace DoubleSix.Stakes.Split

variable {U V : ℕ} {R : ℝ}

def Above (x : ℝ) : Prop := 11/10 ≤ x ∨ (1 ≤ x ∧ 0 < disc x)

theorem choose (good : Above R) : ∃ r e, r < R ∧ StepSize r e := by
  let w := min R (11/10)
  have whi : w ≤ 11/10 := min_le_right _ _
  have wR : w ≤ R := min_le_left _ _
  have wh : 1 ≤ w ∧ 0 < disc w := by
    rcases good with high|h
    · rw [show w=11/10 from min_eq_right high]
      norm_num [disc]
    by_cases big : 11/10 ≤ R
    · rw [show w=11/10 from min_eq_right big]
      norm_num [disc]
    rwa [show w=R from min_eq_left (le_of_not_ge big)]
  let r := w - disc w /352
  have price : 0 < disc w := wh.2
  have a : 1 ≤ r := by
    have sq := mul_self_le_mul_self zero_le_one wh.1
    unfold r disc
    linarith only [sq,wh.1]
  have b : r < w := sub_lt_self _ (div_pos price (by norm_num))
  have t : 0 < disc r := by
    have sq := mul_self_le_mul_self (zero_le_one.trans a) b.le
    have z : disc w = 352*(w-r) := by unfold r; ring
    unfold disc at price z ⊢
    linarith only [price,z,sq]
  have pos : 0 < 24*(13*r+2)*r := by
    have p := zero_lt_one.trans_le a
    exact mul_pos (mul_pos (by norm_num) (by linarith)) p
  let e := disc r / (24*(13*r+2)*r)
  refine ⟨r,e,b.trans_le wR,a,b.le.trans whi,div_pos t pos,?_⟩
  have c : e*(24*(13*r+2)*r)=disc r := div_mul_cancel₀ _ pos.ne'
  linarith only [c]

theorem advanced (hv : 0 < V) (h : Above (U/(V:ℝ))) :
    ∃ q : ℝ, GeometricPlan U V q := by
  obtain ⟨r,e,lt,a⟩ := choose h
  obtain ⟨i,b⟩ := exists_nat_gt (1/e)
  have time : 1 ≤ 4/5+i*e := by linarith only [(div_lt_iff₀ a.step).mp b]
  obtain ⟨M,m0,size,room⟩ := budget ((lt_div_iff₀ (Nat.cast_pos.mpr hv)).mp lt) (24*2^i)
  let q := (M+1)/M
  have exact_q : q*M=M+1 := div_mul_cancel₀ _ m0.ne'
  have rate := exponential m0 exact_q size room
  have six : 6 ≤ 24*2^i :=
    (by decide : 6 ≤ 24).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide : 0<2)))
  have price := (rate.win 6 (by decide) six).2
  have cost := (rate.up six).trans rate.small
  refine ⟨q,(lt_div_iff₀ m0).mpr (by linarith),?_,start rate a le_rfl time⟩
  linarith only [cost,price]

theorem example_1098 : ∃ q : ℝ, GeometricPlan 549 500 q :=
  advanced (by decide) (Or.inr (by norm_num [disc]))

theorem estimate {f : Scores} (g : Principle f) (hv : 0 < V) (h : Above (U/(V:ℝ))) :
    ∃ q : ℝ, 1 < q ∧ ∀ n m, f n m * q^(V*n) ≤ q^(U*(m-1)) := by
  obtain ⟨q,hq⟩ := advanced hv h
  exact ⟨q,hq.1,hq.gap hv g⟩

#print axioms advanced
#print axioms example_1098
#print axioms estimate
end DoubleSix.Stakes.Split
