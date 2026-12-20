import Mathlib.Data.Real.Archimedean

/-! An elementary common-atom bound for a six-term nonlinear recurrence.
Inputs in a sliding window share a positive fraction of the location of
the most recent input in its interval. This yields geometric contraction
of that interval even if the optimal decisions vary with the score. -/
namespace DoubleSix.Series

def Within (x : ℕ → ℝ) (n : ℕ) (l u : ℝ) : Prop :=
  ∀ i, n ≤ i → i ≤ n+5 → l ≤ x i ∧ x i ≤ u

structure Bias (x : ℕ → ℝ) (a L U : ℝ) : Prop where
  pos : 0 < a
  cap : a ≤ 1
  step : ∀ {n l u}, L ≤ l → u ≤ U → Within x n l u →
    a * (x (n+5) - l) ≤ x (n+6) - l ∧ a * (u - x (n+5)) ≤ u - x (n+6)

variable {x : ℕ → ℝ} {a L U l u : ℝ} {n : ℕ}

theorem Bias.persist (b : Bias x a L U) (ll : L ≤ l) (uu : u ≤ U) (w : Within x n l u)
    (k : ℕ) : Within x (n+k) l u ∧
    a^k * (x (n+5) - l) ≤ x (n+k+5) - l ∧ a^k * (u - x (n+5)) ≤ u - x (n+k+5) := by
  induction k with
  | zero =>
    rw [Nat.add_zero,pow_zero,one_mul,one_mul]
    exact ⟨w,le_rfl,le_rfl⟩
  | succ k ih =>
    have s := b.step ll uu ih.1
    have p := ih.1 (n+k+5) (by omega) le_rfl
    have q1 := (mul_nonneg b.pos.le (sub_nonneg.mpr p.1)).trans s.1
    have q2 := (mul_nonneg b.pos.le (sub_nonneg.mpr p.2)).trans s.2
    rw [show n+k.succ+5=n+k+6 by omega,pow_succ',mul_assoc,mul_assoc a (a^k)]
    refine ⟨?_,(mul_le_mul_of_nonneg_left ih.2.1 b.pos.le).trans s.1,
      (mul_le_mul_of_nonneg_left ih.2.2 b.pos.le).trans s.2⟩
    intro i h g
    by_cases e : i=n+k+6
    · rw [e]
      exact ⟨sub_nonneg.mp q1,sub_nonneg.mp q2⟩
    exact ih.1 i (by omega) (by omega)

theorem Bias.shrink (b : Bias x a L U) (ll : L ≤ l) (uu : u ≤ U) (w : Within x n l u) :
    ∃ l' u', l ≤ l' ∧ u' ≤ u ∧ Within x (n+6) l' u' ∧
      u'-l'=(1-a^6)*(u-l) := by
  let A := a^6 * (x (n+5) - l)
  let B := a^6 * (u - x (n+5))
  have p := w (n+5) (by omega) le_rfl
  have pa : 0 ≤ A := mul_nonneg (pow_pos b.pos _).le (sub_nonneg.mpr p.1)
  have pb : 0 ≤ B := mul_nonneg (pow_pos b.pos _).le (sub_nonneg.mpr p.2)
  refine ⟨A+l,u-B,le_add_of_nonneg_left pa,sub_le_self _ pb,?_,?_⟩
  · intro i h g
    let k := i-(n+5)
    have hk : k ≤ 6 := by unfold k; omega
    have small : a^6 ≤ a^k := by
      have z := mul_le_mul_of_nonneg_right
        (pow_le_one₀ b.pos.le b.cap (n:=6-k)) (pow_pos b.pos k).le
      rwa [← pow_add,Nat.sub_add_cancel hk,one_mul] at z
    have s := (b.persist ll uu w k).2
    rw [show n+k+5=i by unfold k; omega] at s
    exact ⟨le_sub_iff_add_le.mp
        ((mul_le_mul_of_nonneg_right small (sub_nonneg.mpr p.1)).trans s.1),
      le_sub_comm.mp ((mul_le_mul_of_nonneg_right small (sub_nonneg.mpr p.2)).trans s.2)⟩
  · rw [sub_mul,one_mul,← sub_add_sub_cancel u (x (n+5)) l,mul_add]
    change u-B-(A+l) = _ - (B+A)
    rw [sub_add_sub_cancel,sub_sub,sub_sub]
    congr 1
    ac_rfl

theorem Bias.blocks (b : Bias x a L U) (w : Within x 0 L U) (k : ℕ) :
    ∃ l u, L ≤ l ∧ u ≤ U ∧ Within x (6*k) l u ∧
      u-l = (1-a^6)^k*(U-L) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,pow_zero,one_mul]
    exact ⟨L,U,le_rfl,le_rfl,w,rfl⟩
  | succ k ih =>
    obtain ⟨l,u,ll,uu,h,e⟩ := ih
    obtain ⟨r,t,lr,tu,p,q⟩ := b.shrink ll uu h
    rw [Nat.mul_succ,pow_succ',mul_assoc,← e]
    exact ⟨r,t,ll.trans lr,tu.trans uu,p,q⟩

#print axioms Bias.blocks
end DoubleSix.Series
