import DoubleSix.UniformLimit
import DoubleSix.ChanceBound

/-! Dyadic finite-score error, uniform in the score pair and
the stake ceiling. All constants below are explicit. -/
namespace DoubleSix.CapRate
open DoubleSix.Surface DoubleSix.Exponential DoubleSix.Contest
open DoubleSix.Boundary DoubleSix.Series Real
noncomputable section

def height : ℝ := 2^66
def delta (q : ℕ) : ℝ := 1/2^q
def smooth (q : ℕ) : ℝ := 6*height*4^q
def error (q n : ℕ) : ℝ := fund (smooth q) (q+1) + 3*delta q*n

theorem height_at (h : ℕ) (hp : 0 < h) : Big (exp (height/2^h)) h := by
  have p : 0 < height/2^h := by unfold height;positivity
  have eq : exp (height/2^h)^(2^h:ℕ) = exp 1^(2^66:ℕ) := by
    rw [← exp_nat_mul,← exp_nat_mul]
    push_cast
    congr 1
    rw [mul_div_cancel₀ _ (by positivity),mul_one]
    norm_num [height]
  refine ⟨hp,one_le_exp_iff.mpr p.le,?_,?_⟩
  · rw [eq];exact tall_one.large
  rw [eq];exact tall_one.guarantee

theorem data (q : ℕ) : 0 < delta q ∧ delta q ≤ 1 ∧ Big (exp (2*delta q)) (65+q) ∧
    0 < smooth q ∧ (depth (65+q):ℝ) ≤ smooth q * delta q ∧
    log 2 - log (delta q) ≤ q+1 := by
  have p : 0 < (2:ℝ)^q := by positivity
  have z : (1:ℝ) ≤ 2^q := one_le_pow₀ (by norm_num)
  refine ⟨by unfold delta;positivity, (div_le_one p).mpr z, ?_, by unfold smooth height;positivity, ?_, ?_⟩
  · have eq : 2*delta q = height/2^(65+q) := by
      unfold delta height
      rw [pow_add]
      field_simp
      ring
    rw [eq]
    exact height_at _ (by omega)
  · refine le_of_eq ?_
    unfold depth smooth height delta
    push_cast
    rw [pow_add,pow_add,show (4:ℝ)=2^2 by norm_num, pow_right_comm]
    field_simp
    ring
  unfold delta
  rw [log_div one_ne_zero p.ne',log_one,log_pow]
  have w : log 2 ≤ 1 := by linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith only [w,mul_le_mul_of_nonneg_left w (Nat.cast_nonneg (α:=ℝ) q)]

theorem finite (q k n m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    rate k n m - log 2 ≤ cost k n m ∧ cost k n m ≤ rate k n m + error q n := by
  obtain ⟨ep,one,big,p,size,lim⟩ := data q
  exact ⟨by linarith only [upper_cost hk n hm],by
    unfold error
    linarith only [bound hk ep one (precise ep big) p size lim n hm]⟩

theorem ordinary (q n m : ℕ) (hm : 0 < m) :
    MatchRate.rate n m - log 2 ≤ MatchRate.cost n m ∧
    MatchRate.cost n m ≤ MatchRate.rate n m + error q n := by
  obtain ⟨ep,one,big,p,size,lim⟩ := data q
  obtain ⟨t,rt⟩ := law.exists_root.exists
  obtain ⟨a,b,v,w,r⟩ := common_edge rt ep
  have u : MatchRate.family.accepts a b := by
    rcases v 1 with flat|test
    · exact Or.inl flat
    have ap := one_lt_exp_iff.mp test.gain
    obtain ⟨h,hi⟩ := enough test.gain
    exact (coincide hi ap (Nat.lt_succ_self h) le_rfl).mp (v (h+1))
  have z := sufficient rt (v 1) p.le (r.trans ((edge_size ep one).trans lim))
  constructor
  · linarith only [MatchRate.upper_cost n hm]
  unfold error
  linarith only [MatchRate.uniform rt u w ep one big p size n hm,z.2]

theorem exact_cap {h : ℕ} (hp : 0 < h) {x y : ℝ} (px : 0 ≤ x) (py : 0 ≤ y) :
    max (height/2^h*x) (rate (h+1) x y) = max (height/2^h*x) (MatchRate.rate x y) :=
  clipped (height_at h hp) (by unfold height;positivity) (Nat.lt_succ_self h) px py

#print axioms data
#print axioms finite
#print axioms ordinary
#print axioms exact_cap
end
end DoubleSix.CapRate
