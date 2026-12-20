import DoubleSix.RateEnvelope

/-! Entropy bounds that do not require solving standard board prices.
The comparison with a fair point race can be strengthened with any
proved positive lower bound on the critical ratio. -/
namespace DoubleSix.MatchRate
open DoubleSix.Surface DoubleSix.Exponential DoubleSix.Boundary DoubleSix.Series Real
noncomputable section

variable {x y u v a b p q r t : ℝ}

theorem tangent_log (pu : 0 < u) (a : ℝ) : u*(a-log u) ≤ exp a-u := by
  have z := add_one_le_exp (a-log u)
  rw [exp_sub,exp_log pu,le_div_iff₀ pu] at z
  linarith only [z]

theorem budget_pair (low : r ≤ Tilt.critical) (ok : family.accepts a b) :
    r*exp a + exp (-b) ≤ r+1 := by
  rcases ok with ⟨rfl,rfl⟩|test
  · simp
  have e := mul_le_mul_of_nonneg_right low (sub_nonneg.mpr test.gain.le)
  linarith only [test.tangent,e]

theorem entropy_dual (low : r ≤ Tilt.critical) (pr : 0 ≤ r) (pu : 0 < u) (pv : 0 < v)
    (pp : 0 ≤ p) (sum : r*u+v = r+1) (cx : p*r*u=x) (cy : p*v=y) :
    rate x y ≤ x*log u + y*log v := by
  apply maximal
  intro a b ok
  have X : x*(a-log u) ≤ p*r*(exp a-u) := by
    rw [← cx,mul_assoc (p*r)]
    exact mul_le_mul_of_nonneg_left (tangent_log pu a) (mul_nonneg pp pr)
  have Y : y*((-b)-log v) ≤ p*(exp (-b)-v) := by
    rw [← cy,mul_assoc p]
    exact mul_le_mul_of_nonneg_left (tangent_log pv _) pp
  have cap : p*(r*exp a+exp (-b)) ≤ p*(r*u+v) := by
    rw [sum]
    exact mul_le_mul_of_nonneg_left (budget_pair low ok) pp
  unfold line
  linarith only [X,Y,cap]

def entropy (r x y : ℝ) :=
  x * log ((r+1)*x/(r*(x+y))) + y * log ((r+1)*y/(x+y))

theorem information (low : r ≤ Tilt.critical) (pr : 0 < r) (px : 0 < x) (py : 0 < y) :
    rate x y ≤ entropy r x y := by
  unfold entropy
  have p := add_pos px py
  exact entropy_dual (p:=(x+y)/(r+1)) low pr.le (by positivity) (by positivity)
    (by positivity) (by field_simp; ring) (by field_simp; ring) (by field_simp; ring)

theorem fair (px : 0 < x) (py : 0 < y) : rate x y ≤ entropy 1 x y :=
  information Tilt.start zero_lt_one px py

theorem edgeLine (rt : Root H t) (px : 0 < x) (py : 0 < y) :
    x*log (t*x/(x+y)) + y*log (y/(x+y)) ≤ rate x y := by
  have tp := zero_lt_one.trans_le rt.1
  have s := add_pos px py
  have d : 0 < y/(x+y) := by positivity
  have small := (div_le_iff₀ s).mpr (show y ≤ 1*(x+y) by linarith only [px])
  have pa : 0 < t*x/(x+y) := by positivity
  have lt : t*x/(x+y) < t := (div_lt_iff₀ s).mpr (by linarith only [mul_pos tp py])
  rcases le_or_gt (t*x/(x+y)) 1 with cheap|one
  · have a := log_le_log pa cheap
    have b := log_le_log d small
    rw [log_one] at a b
    exact (add_nonpos (mul_nonpos_of_nonneg_of_nonpos px.le a)
      (mul_nonpos_of_nonneg_of_nonpos py.le b)).trans (nn family px.le py.le)
  have e : y/(x+y) = 1-(t*x/(x+y))/t := by field_simp; ring
  have ok : family.accepts (log (t*x/(x+y))) (-log (y/(x+y))) := by
    refine Or.inr ?_
    rw [neg_neg,exp_log pa,exp_log d,e]
    exact test_exists rt one lt
  have h : line (log (t*x/(x+y))) (-log (y/(x+y))) x y ≤ rate x y :=
    (face ok).price x y px.le py.le
  unfold line at h
  linarith only [h]

theorem universal_edge (px : 0 < x) (py : 0 < y) :
    x*(log 2 / 6 + log (x/(x+y))) + y*log (y/(x+y)) ≤ rate x y := by
  obtain ⟨t,rt⟩ := law.exists_root.exists
  have h := log_le_log (by norm_num : (0:ℝ)<2) (law.range rt).1
  rw [log_pow] at h
  norm_num at h
  refine le_trans ?_ (edgeLine rt px py)
  rw [mul_div_assoc t,log_mul (zero_lt_one.trans_le rt.1).ne' (by positivity)]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (by linarith only [h] : log 2 / 6 ≤ log t) _) px.le) _

#print axioms information
#print axioms fair
#print axioms universal_edge
end
end DoubleSix.MatchRate
