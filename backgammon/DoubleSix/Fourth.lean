import DoubleSix.Coupled

/-! In the four-away test, the loss of a single point leads to the
three-away opening. Its residual contributes the additional Crawford
term. Verify the reduction to one homogeneous six-score test. -/
namespace DoubleSix.Series

variable {K N : ℕ} {h P C G x y : Reward}

theorem residual_scale (h x : Reward) (a : ℝ) (i : ℕ) :
    residual h (fun n => a*x n) i = a * residual h x i := by
  unfold residual
  rw [mul_sub,← dot_mul]
  rfl

theorem residual_sum (h x y : Reward) (i : ℕ) :
    residual h (fun n => x n + y n) i = residual h x i + residual h y i := by
  unfold residual
  rw [← add_sub_add_comm,← dot_add]
  rfl

theorem basket_scale (p : Stencil) (x : Reward) (b : ℝ) (i : ℕ) :
    basket p (fun n => b*x n) i = b*basket p x i := by
  induction p with
  | nil => simp [basket]
  | cons t p ih =>
    rcases t with ⟨j,a⟩
    simp only [basket]
    rw [ih,mul_add,mul_left_comm a]

theorem Follows.replace (hy : Follows h (K+6) y)
    (e : ∀ i, K ≤ i → x i = y i) : Follows h (K+6) x := by
  intro i hi
  rw [e i (by omega),hy i hi]
  apply dot_ext
  intro j hj
  unfold Award at hj
  exact (e (i-j) (by omega)).symm

theorem fourth_seed (p : Stencil) (u v w b B : ℝ) (hb : 0 ≤ b)
    (hp : Follows h N P) (hc : Follows h N C)
    (hg : ∀ i, K ≤ i → residual h G i = b * C i)
    (start : N ≤ K) (late : ∀ z ∈ p, N+z.1 ≤ K+6)
    (test : Seeds K fun i => basket p (fun n => P n + B*C n) i + u*C i) :
    Ladder h K 0 (fun i =>
      basket p (fun n => b*(P n + B*C n)) i +
        residual h (fun n => u*G n + (v*P n + w*C n)) i) := by
  let f := fun n => P n + B*C n
  let r := fun i => basket p f i + u*C i
  have eq (i : ℕ) (hi : K ≤ i) :
      basket p (fun n => b*(P n + B*C n)) i +
        residual h (fun n => u*G n + (v*P n + w*C n)) i = b*r i := by
    have a : residual h P i = 0 := sub_eq_zero.mpr (hp i (by omega))
    have c : residual h C i = 0 := sub_eq_zero.mpr (hc i (by omega))
    unfold r f
    rw [basket_scale,residual_sum,residual_sum,residual_scale,residual_scale,
        residual_scale,a,c,hg i hi,mul_zero,mul_zero,add_zero,add_zero,
        mul_left_comm u b,mul_add]
  have rec : Follows h (K+6) r :=
    ((hp.add (hc.scale B)).basket p late).add
      ((show Follows h (K+6) C from fun i hi => hc i (by omega)).scale u)
  rw [Ladder]
  refine ⟨?_,(rec.scale b).replace eq⟩
  intro i hi hi'
  dsimp only
  rw [eq i hi]
  exact mul_nonneg hb (test i hi hi')

#print axioms fourth_seed
end DoubleSix.Series
