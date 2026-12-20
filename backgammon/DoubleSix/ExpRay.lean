import DoubleSix.ExpStable
import DoubleSix.TiltPhase

/-! Every rational ratio above the critical one admits a genuine
exponential test at that slope. The proof uses the finite linear
reward test and a small-base perturbation at exactly the same limit. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Boundary

variable {A L r p q : ℝ} {h U V : ℕ}

theorem tilted :
    Tracks h (book h A L) (trial (h+1) h r) (fun c d => decode c = decode d) := by
  constructor
  · rfl
  · exact fun cd => cd
  · exact fun _ => amount_le _
  · intro c d cd yes
    obtain ⟨hc,own,small⟩ := (allowed _ _ _ _ _ _ _).mp yes
    change amount c < 2^(h+1) at small
    have hd : (decode d).exponent < h+1 := by rw [← cd]; exact from_price small
    exact ⟨(Tilt.offer _ _ _ _ _).mpr ⟨hd,by rwa [owns,← cd],Or.inl rfl⟩,taken hc hd cd⟩
  intro c d cd yes
  obtain ⟨hd,own,small⟩ := (Tilt.offer _ _ _ _ _).mp yes
  have hc : (decode c).exponent < h+2 := by rw [cd]; omega
  have bound : amount c < 2^h := by
    rw [amount,cd]
    exact small.resolve_left (by decide)
  exact ⟨(allowed _ _ _ _ _ _ _).mpr ⟨hc,by rwa [owns,cd],bound⟩,taken hc hd cd⟩

theorem via_curve (curve : CurveTest U V (depth h) q p r) (neg : W h r ≤ 0) :
    J h (q^V) (1/q^U) ≤ 1 := by
  have rel := tilted (h:=h) (A:=q^V) (L:=1/q^U) (r:=r)
  let t := affine p 1 curve.pos zero_le_one
  have pay (x i) (pos : 0 < i) (cap : i ≤ depth h) :
      unit.eval (prize (q^V) (1/q^U) x i) ≤ t.eval (reward r x i) := by
    unfold t
    rw [identity,affine_eval,one_mul]
    cases x
    · simp only [prize,reward,Bool.false_eq_true,if_false,← pow_mul]
      exact (curve.win i pos cap).2
    simp only [prize,reward,if_true,div_pow,one_pow,← pow_mul]
    linarith only [(curve.loss i pos cap).2]
  unfold book menu trial at rel
  have cmp := rel.opening (u:=unit) (v:=t) (i:=0) (j:=0)
    (by unfold t; rw [identity,affine_eval]; norm_num) pay
  change unit.eval (J _ _ _) ≤ t.eval (W h r) at cmp
  unfold t at cmp
  rw [identity,affine_eval] at cmp
  linarith only [cmp,mul_nonpos_of_nonneg_of_nonpos curve.pos neg]

theorem ray (hv : 0 < V) (high : critical < U/(V:ℝ)) :
    ∃ q : ℝ, 1 < q ∧ Test (q^V) (1/q^U) := by
  let w := min (U/(V:ℝ)) 2
  let r := (critical+w)/2
  have c : critical < w := lt_min high (by linarith only [Tilt.quadratic.1])
  have u : critical < r := by unfold r; linarith only [c]
  have a : r < w := by unfold r; linarith only [c]
  obtain ⟨h,H⟩ := negative_test u (a.le.trans (min_le_right _ _))
  have gap := (lt_div_iff₀ (Nat.cast_pos.mpr hv)).mp (a.trans_le (min_le_left _ _))
  obtain ⟨q,p,one,curve⟩ := setup gap (depth h)
  have pq := zero_lt_one.trans one
  refine ⟨q,one,one_lt_pow₀ one hv.ne',by positivity,?_,h,via_curve curve H.le⟩
  rw [div_le_iff₀ (pow_pos pq U),one_mul]
  exact one_le_pow₀ one.le

#print axioms via_curve
#print axioms ray
end DoubleSix.Exponential
