import DoubleSix.UniformTrack
import DoubleSix.CapStabilize

/-! A comparison with a bounded test depth for every symmetric cap.
Even when large offers are legal the lower bound needs to propagate
only a fixed number of neighboring scores. -/
namespace DoubleSix.CapRate
open DoubleSix.Surface DoubleSix.Exponential DoubleSix.Contest
open DoubleSix.Boundary DoubleSix.Series Real
noncomputable section
variable {K T ε θ : ℝ} {k h n m : ℕ}

structure Allow (h : ℕ) (ε θ : ℝ) : Prop where
  pos : 0 < θ
  room : θ ≤ ε
  test : ∀ a b, 0 ≤ a → 0 ≤ b →
    J h (exp (a+2*ε)) (exp (-(b+ε))) ≤
      Full.openingValue (extended h (exp (a+2*ε)) (exp (-(b+θ))))

theorem precise (ep : 0 < ε) (high : Big (exp (2*ε)) h) : Allow h ε ε := by
  refine ⟨ep,le_rfl,?_⟩
  intro a b pa pb
  have big := high.mono (exp_le_exp.mpr (le_add_of_nonneg_left pa))
  exact (big.opening (exp_pos _).le
    (exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg pb ep.le)))).ge

theorem uniform_step (ep : 0 < ε) (small : ε ≤ 1) (high : Allow h ε θ)
    (t0 : 0 < T) (size : (depth h:ℝ) ≤ T*θ)
    (le : m < n) (room : 24*T < m)
    (prev : ∀ i j : ℕ, i+j < n+m → 0 < j → bidPrice k K T ε i j ≤ F k i j) :
    bidPrice k K T ε n m ≤ F k n m := by
  have scale := size.trans (mul_le_mul_of_nonneg_left high.room t0.le)
  rcases le_or_gt k h with low|inc
  · have cut : Heat.D k ≤ depth h :=
      Nat.mul_le_mul_right 3 (Nat.pow_le_pow_right (by decide) (by omega))
    exact advance ep small t0 ((Nat.cast_le.mpr cut).trans scale) le room prev
  have D := MatchRate.depth_bound h
  have dt := scale.trans (mul_le_of_le_one_right t0.le small)
  have far : depth h < m := by
    have : (depth h:ℝ) < m := by linarith only [dt,t0,room]
    exact_mod_cast this
  have mp : 1 < m := (D.1.trans D.2).trans_lt far
  have yp : (1:ℝ) ≤ m := by exact_mod_cast mp.le
  have xy : (m:ℝ) ≤ n := by exact_mod_cast le.le
  obtain ⟨a,b,p⟩ := Surface.choose (family k) T (n:ℝ) m high.pos
  have pa := p.valid.nonneg
  have pb := p.valid.cost
  have weak : Near (family k) T ε n m a b :=
    ⟨p.valid,p.good,by linarith only [p.gap,high.room]⟩
  have reject := weak.outside t0.le ep small yp xy room.le
  have gain : 1 < exp (a+2*ε) := one_lt_exp_iff.mpr (by linarith only [pa,ep])
  have smallL : exp (-(b+ε)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg pb ep.le))
  have fail : 1 ≤ J h (exp (a+2*ε)) (exp (-(b+ε))) := by
    by_contra! low
    exact reject (Or.inr ⟨gain,exp_pos _,smallL,(less _ _ inc.le).trans low.le⟩)
  have price := fail.trans (high.test a b pa pb)
  have py := zero_le_one.trans yp
  have px := py.trans xy
  have money : 0 ≤ bidPrice k K T ε n m := (exp_pos _).le
  refine (le_mul_of_one_le_right money price).trans (lower_at_height
    (mp.trans le) mp inc (D.2.trans (far.trans le).le) money ?_ ?_)
  · intro i jp jd
    have hi : (1:ℝ) ≤ i := by exact_mod_cast jp
    have d : (i:ℝ) ≤ T*ε := (Nat.cast_le.mpr jd).trans scale
    apply le_trans _ (prev (n-i) m (by omega) (by omega))
    unfold bidPrice budget
    rw [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_sub (by omega : i ≤ n)]
    linarith only [weak.win t0 px py ep.le hi d]
  intro i jp jd
  have hi : (1:ℝ) ≤ i := by exact_mod_cast jp
  have d : (i:ℝ) ≤ T*θ := (Nat.cast_le.mpr jd).trans size
  apply le_trans _ (prev n (m-i) (by omega) (by omega))
  unfold bidPrice budget
  rw [← exp_nat_mul,← exp_add,exp_le_exp,Nat.cast_sub (by omega : i ≤ m)]
  linarith only [p.loss t0 px py high.pos.le hi d]

#print axioms uniform_step
end
end DoubleSix.CapRate
