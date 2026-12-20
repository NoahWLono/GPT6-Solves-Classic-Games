import DoubleSix.CellPrice
import DoubleSix.InfRate

/-! No continuum of successful maximizing payout pairs is possible
in a positive interior direction, even if the score ratio is irrational. -/
namespace DoubleSix.MatchRate
open DoubleSix.Surface DoubleSix.Exponential DoubleSix.Cell Real
noncomputable section

def score (x y : ℝ) (u : Bases) := line (log u.1) (-log u.2) x y
def Optimal (x y : ℝ) (u : Bases) : Prop := Test u.1 u.2 ∧ score x y u = rate x y
abbrev Optima (x y : ℝ) := {u // Optimal x y u}

variable {x y A L : ℝ} {u v : Bases}

theorem accepts_log (ok : Test A L) : family.accepts (log A) (-log L) := by
  refine Or.inr ?_
  rwa [neg_neg,exp_log (zero_lt_one.trans ok.gain),exp_log ok.loss]

theorem score_le (px : 0 ≤ x) (py : 0 ≤ y) (ok : Test u.1 u.2) :
    score x y u ≤ rate x y := (face (accepts_log ok)).price x y px py

theorem log_gap {a b : ℝ} (pa : 0 < a) (pb : 0 < b) :
    log a + log b ≤ 2*log ((a+b)/2) ∧
    (a ≠ b → log a + log b < 2*log ((a+b)/2)) := by
  have e : 2*log ((a+b)/2) = log (((a+b)/2)^2) := by rw [log_pow]; norm_num
  rw [e,← log_mul pa.ne' pb.ne']
  constructor
  · exact log_le_log (mul_pos pa pb) (by linarith only [sq_nonneg (a-b)])
  intro ne
  exact log_lt_log (mul_pos pa pb) (by linarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)])

theorem separate (px : 0 < x) (py : 0 < y) (p : Optimal x y u) (q : Optimal x y v)
    (mix : Test (midpoint u v).1 (midpoint u v).2) : u = v := by
  have bestMix := score_le (u:=midpoint u v) px.le py.le mix
  have ea := p.2
  have eb := q.2
  unfold score line at bestMix ea eb
  simp only [midpoint] at bestMix
  have win := log_gap (zero_lt_one.trans p.1.gain) (zero_lt_one.trans q.1.gain)
  have loss := log_gap p.1.loss q.1.loss
  apply Prod.ext
  · by_contra ne
    linarith only [ea,eb,bestMix,mul_lt_mul_of_pos_right (win.2 ne) px,
      mul_le_mul_of_nonneg_right loss.1 py.le]
  by_contra ne
  linarith only [ea,eb,bestMix,mul_le_mul_of_nonneg_right win.1 px.le,
    mul_lt_mul_of_pos_right (loss.2 ne) py]

theorem common (px : 0 ≤ x) (py : 0 < y) (pos : 0 < rate x y) :
    ∃ h : ℕ, ∀ u, Optimal x y u → J h u.1 u.2 ≤ 1 := by
  have dp := div_pos pos (by linarith only [px] : 0 < x+1)
  obtain ⟨h,big⟩ := enough (one_lt_exp_iff.mpr dp)
  refine ⟨h,fun u ok => ?_⟩
  have t := win_mem px py pos big (accepts_log ok.1) ok.2.ge
  have hi : J h (exp (log u.1)) (exp (- -log u.2)) ≤ 1 := t.2
  rwa [neg_neg,exp_log (zero_lt_one.trans ok.1.gain),exp_log ok.1.loss] at hi

theorem optimum_set (px : 0 ≤ x) (py : 0 < y) (pos : 0 < rate x y) :
    Nonempty (Optima x y) ∧ Finite (Optima x y) := by
  obtain ⟨a,b,test,e⟩ := attained px py pos
  have xp := pos.trans_le (top family px py.le)
  constructor
  · refine ⟨⟨⟨exp a,exp (-b)⟩,test,?_⟩⟩
    simpa only [score,log_exp,neg_neg] using e
  obtain ⟨h,price⟩ := common px py pos
  obtain ⟨I,fi,t,sep⟩ := Cell.group h
  refine Finite.of_injective (fun u : Optima x y => t u.val) ?_
  intro u v eq
  exact Subtype.ext (separate xp py u.property v.property
    (sep _ _ eq u.property.1 v.property.1 (price _ u.property) (price _ v.property)))

#print axioms optimum_set
end
end DoubleSix.MatchRate
