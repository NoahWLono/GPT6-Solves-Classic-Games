import DoubleSix.RateBarrier

/-! Interior induction on the total remaining score. A price just
outside the support family fails the test, which is exactly the
direction needed to propagate a lower bound. -/
namespace DoubleSix.MatchRate
open DoubleSix.Surface DoubleSix.Exponential DoubleSix.Contest
open DoubleSix.Boundary DoubleSix.Series Real
noncomputable section

variable {K T ε t a b : ℝ} {n m h : ℕ}

theorem depth_bound (h : ℕ) : 1 ≤ 2^(h+1) ∧ 2^(h+1) ≤ depth h := by
  have p : 1 ≤ 2^(h+1) := one_le_pow₀ (by decide)
  unfold depth
  rw [show h+2=h+1+1 by omega,pow_succ]
  omega

theorem advance (ep : 0 < ε) (small : ε ≤ 1) (high : Big (exp (2*ε)) h)
    (t0 : 0 < T) (scale : (depth h:ℝ) ≤ T*ε)
    (le : m < n) (room : 24*T < m)
    (prev : ∀ i j : ℕ, i+j < n+m → 0 < j → offer K T ε i j ≤ standard i j) :
    offer K T ε n m ≤ standard n m := by
  have D := depth_bound h
  have dt := scale.trans (mul_le_of_le_one_right t0.le small)
  have far : depth h < m := by
    have : (depth h:ℝ) < m := by linarith only [dt,t0,room]
    exact_mod_cast this
  have mp : 1 < m := (D.1.trans D.2).trans_lt far
  have yp : (1:ℝ) ≤ m := by exact_mod_cast mp.le
  have xy : (m:ℝ) ≤ n := by exact_mod_cast le.le
  obtain ⟨a,b,pa,pb,reject,win,loss⟩ :=
    Surface.step family t0 ep small yp xy room.le
  have gain : 1 < exp (a+2*ε) := one_lt_exp_iff.mpr (by linarith only [pa,ep])
  have smallL : exp (-(b+ε)) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr (add_nonneg pb ep.le))
  have price : 1 ≤ J h (exp (a+2*ε)) (exp (-(b+ε))) := by
    by_contra! low
    exact reject (Or.inr ⟨gain,exp_pos _,smallL,h,low.le⟩)
  have big := high.mono (exp_le_exp.mpr (le_add_of_nonneg_left pa))
  have money : 0 ≤ offer K T ε n m := (exp_pos _).le
  refine (le_mul_of_one_le_right money price).trans (lower_standard big
    (exp_pos _).le smallL (mp.trans le) mp (D.2.trans (far.trans le).le) money ?_ ?_)
  · intro j jp jd
    have p : (1:ℝ) ≤ j := by exact_mod_cast jp
    have d : (j:ℝ) ≤ T*ε := (Nat.cast_le.mpr jd).trans scale
    exact (win_step (by omega : j ≤ n) (win _ p d)).trans (prev (n-j) m (by omega) (by omega))
  intro j jp jd
  have p : (1:ℝ) ≤ j := by exact_mod_cast jp
  have d : (j:ℝ) ≤ T*ε := (Nat.cast_le.mpr jd).trans scale
  exact (loss_step (by omega : j ≤ m) (loss _ p d)).trans (prev n (m-j) (by omega) (by omega))

theorem barrier (rt : Root H t) (ok : family.accepts a b) (close : log t ≤ a+ε)
    (ep : 0 < ε) (small : ε ≤ 1) (high : Big (exp (2*ε)) h)
    (t0 : 0 < T) (scale : (depth h:ℝ) ≤ T*ε) (n : ℕ) (hm : 0 < m) :
    offer (reserve T t a b) T ε n m ≤ standard n m := by
  suffices d : ∀ z i j : ℕ, i+j < z → 0 < j →
      offer (reserve T t a b) T ε i j ≤ standard i j from d (n+m+1) n m (by omega) hm
  intro z
  induction z with
  | zero => omega
  | succ z ih =>
    intro i j lt jp
    rcases le_or_gt i j with le|le
    · exact ahead_bound t0.le ep.le (funded rt t0.le ok) le jp
    rcases le_or_gt (j:ℝ) (24*T) with room|room
    · exact edge_bound rt t0.le ep.le ok close jp room
    exact advance ep small high t0 scale le room fun x y xy => ih x y (by omega)

theorem uniform (rt : Root H t) (ok : family.accepts a b) (close : log t ≤ a+ε)
    (ep : 0 < ε) (small : ε ≤ 1) (high : Big (exp (2*ε)) h)
    (t0 : 0 < T) (scale : (depth h:ℝ) ≤ T*ε) (n : ℕ) (hm : 0 < m) :
    cost n m ≤ reserve T t a b + rate n m + 3*ε*n := by
  have c := (affordable hm).mp (barrier rt ok close ep small high t0 scale n hm)
  unfold budget at c
  exact c.trans (add_le_add_right (add_le_add_left
    (under family t0.le (Nat.cast_nonneg n) (Nat.cast_nonneg m)) _) _)

theorem finite_error (ep : 0 < ε) (small : ε ≤ 1) :
    ∃ K, 0 ≤ K ∧ ∀ n m : ℕ, 0 < m → cost n m ≤ K + rate n m + 3*ε*n := by
  obtain ⟨t,rt⟩ := law.exists_root.exists
  obtain ⟨a,b,ok,close⟩ := nearEdge rt ep
  obtain ⟨h,big⟩ := enough (one_lt_exp_iff.mpr (show 0 < 2*ε by positivity))
  let T := (depth h:ℝ)/ε
  have d : (0:ℝ) < depth h := by
    have lo := (depth_bound h).1.trans (depth_bound h).2
    exact_mod_cast (show 0 < depth h by omega)
  have pt := div_pos d ep
  have size : (depth h:ℝ) ≤ T*ε := (div_mul_cancel₀ _ ep.ne').ge
  exact ⟨reserve T t a b,(log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans (funded rt pt.le ok),
    fun i _ jp => uniform rt ok close ep small big pt size i jp⟩

theorem two_sided (ep : 0 < ε) (small : ε ≤ 1) :
    ∃ K, 0 ≤ K ∧ ∀ n m : ℕ, 0 < m →
      exp (-(K + rate n m + 3*ε*n)) ≤ standard n m ∧
      standard n m ≤ 2 * exp (-(rate n m)) := by
  obtain ⟨K,p,hk⟩ := finite_error ep small
  refine ⟨K,p,fun i j jp => ⟨?_,upper i jp⟩⟩
  rw [← le_log_iff_exp_le (positive i jp)]
  have ineq := hk i j jp
  unfold cost at ineq
  linarith only [ineq]

#print axioms advance
#print axioms barrier
#print axioms uniform
#print axioms two_sided
end
end DoubleSix.MatchRate
