import DoubleSix.ExpContinuous
import DoubleSix.RateShape

/-! The successful moment tests need not be compact as a whole.
A positive bid in an interior direction discards both singular ends
and gives one common finite set of cube permissions. -/
namespace DoubleSix.MatchRate
open DoubleSix.Surface DoubleSix.Exponential Real
noncomputable section

variable {x y a b δ z : ℝ} {h : ℕ}

def window (δ r : ℝ) (h : ℕ) :=
  (Set.Icc δ 1 ×ˢ Set.Icc 0 r) ∩ {q | J h (exp q.1) (exp (-q.2)) ≤ 1}

theorem win_compact (δ r : ℝ) (h : ℕ) : IsCompact (window δ r h) := by
  have ct : Continuous (fun z : ℝ × ℝ => J h (exp z.1) (exp (-z.2))) :=
    (continuous_J h).comp (f:=fun z : ℝ × ℝ => (exp z.1,exp (-z.2)))
      (continuous_fst.rexp.prodMk continuous_snd.neg.rexp)
  exact (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le ct continuous_const)

theorem win_valid {r : ℝ} (dp : 0 < δ) (mem : (a,b) ∈ window δ r h) :
    Test (exp a) (exp (-b)) :=
  ⟨one_lt_exp_iff.mpr (dp.trans_le mem.1.1.1),exp_pos _,
    exp_le_one_iff.mpr (neg_nonpos.mpr mem.1.2.1),h,mem.2⟩

theorem win_mem (px : 0 ≤ x) (py : 0 < y) (pz : 0 < z)
    (big : Big (exp (z / (x+1))) h) (acc : valid a b) (ge : z ≤ line a b x y) :
    (a,b) ∈ window (z / (x+1)) (x/y) h := by
  obtain ⟨pa,aa,pb⟩ := bounded acc
  have denom : 0 < x+1 := by linarith only [px]
  have above : z / (x+1) ≤ a := by
    refine (div_le_iff₀ denom).mpr ?_
    unfold line at ge
    linarith only [pa,ge,mul_nonneg pb py.le]
  have below : b ≤ x/y := by
    refine (le_div_iff₀ py).mpr ?_
    unfold line at ge
    linarith only [ge,pz,mul_le_of_le_one_left px aa]
  refine ⟨⟨⟨above,aa⟩,pb,below⟩,?_⟩
  rcases acc with ⟨rfl,rfl⟩|test
  · exact False.elim ((not_lt_of_ge above) (div_pos pz denom))
  exact ((big.mono (exp_le_exp.mpr above)).check test.gain test.loss test.small).mp test

theorem attained {x y : ℝ} (px : 0 ≤ x) (py : 0 < y) (up : 0 < rate x y) :
    ∃ a b, Test (exp a) (exp (-b)) ∧ line a b x y = rate x y := by
  obtain ⟨c,d,ok,first⟩ : ∃ c d, valid c d ∧ 0 < line c d x y := by
    by_contra! no
    exact (not_lt_of_ge (maximal (f:=family) no)) up
  let z := line c d x y
  let δ := z / (x+1)
  have denom : 0 < x+1 := by linarith only [px]
  have dp : 0 < δ := div_pos first denom
  obtain ⟨h,big⟩ := enough (one_lt_exp_iff.mpr dp)
  have init := win_mem px py first big ok le_rfl
  have compact := win_compact δ (x/y) h
  let Q : ℝ × ℝ → ℝ := fun r => line r.1 r.2 x y
  have cont : Continuous Q := (continuous_fst.mul continuous_const).sub
    (continuous_snd.mul continuous_const)
  obtain ⟨⟨a,b⟩,mem,great⟩ := compact.exists_isMaxOn ⟨_,init⟩ cont.continuousOn
  have good := win_valid (a:=a) (b:=b) dp mem
  have bid : family.accepts a b := Or.inr good
  refine ⟨a,b,good,le_antisymm ((face bid).price x y px py.le) (maximal ?_)⟩
  intro s t acc
  rcases le_total z (line s t x y) with hi|lo
  · exact great (win_mem px py first big acc hi)
  exact lo.trans (great init)

#print axioms attained
end
end DoubleSix.MatchRate
