import DoubleSix.CapUpper

/-! The fixed-cap price surface. Its domain includes k=0. -/
namespace DoubleSix.CapRate
open DoubleSix.Surface DoubleSix.Contest DoubleSix.Exponential DoubleSix.Coordinate
open DoubleSix.Boundary DoubleSix.Series Real
noncomputable section
variable {k n m : ℕ} {a b A L x y t ε : ℝ}

theorem Test.chord (v : Test k A L) : A+L ≤ 2 := by
  by_contra! reverse
  let u : Units := ⟨(A-L)/2,(A+L)/2,by linarith [v.gain,v.small]⟩
  have cmp : Heat.H k (fun p j => u.eval (Heat.z p j)) ≤ Jc k A L := by
    apply Heat.mono
    intro p j one _
    have hi := Heat.chord (zero_lt_one.trans v.gain).le one
    have lo := Heat.chord v.loss.le one
    simp only [pow_one,Nat.cast_one,one_mul] at hi lo
    have hj : (1:ℝ) ≤ j := by exact_mod_cast one
    have q := mul_nonneg (sub_nonneg.mpr hj) (sub_nonneg.mpr reverse.le)
    cases p
    · change (A-L)/2*j+(A+L)/2 ≤ A^j
      linarith only [hi,q]
    change (A-L)/2*(-(j:ℝ))+(A+L)/2 ≤ L^j
    linarith only [lo,q]
  rw [Heat.affine,Heat.fair] at cmp
  have p := cmp.trans v.proof
  change (A-L)/2*0+(A+L)/2 ≤ 1 at p
  linarith

def valid (k : ℕ) (a b : ℝ) := (a=0 ∧ b=0) ∨ Test k (exp a) (exp (-b))

theorem bounded (ok : valid k a b) : 0 ≤ a ∧ a ≤ 1 ∧ 0 ≤ b := by
  rcases ok with ⟨rfl,rfl⟩|v
  · exact ⟨le_rfl,zero_le_one,le_rfl⟩
  exact ⟨(one_lt_exp_iff.mp v.gain).le,by linarith only [v.chord,v.loss,add_one_le_exp a],
    neg_nonpos.mp (exp_le_one_iff.mp v.small)⟩

def family (k : ℕ) : Family := ⟨valid k,Or.inl ⟨rfl,rfl⟩,bounded⟩
def rate (k : ℕ) (x y : ℝ) := support (family k) x y
def cost (k n m : ℕ) := -log (F k n m)

theorem zero (k : ℕ) (px : 0 ≤ x) (py : 0 ≤ y) (low : x ≤ y) : rate k x y = 0 := by
  refine le_antisymm (maximal ?_) (nn _ px py)
  intro a b hv
  rcases hv with ⟨rfl,rfl⟩|v
  · simp [line]
  have h : a ≤ b := by linarith only [v.chord,add_one_le_exp a,add_one_le_exp (-b)]
  exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_right h px).trans
    (mul_le_mul_of_nonneg_left low (neg_nonpos.mp (exp_le_one_iff.mp v.small))))

theorem upper_cost (hk : 0 < k) (n : ℕ) (hm : 0 < m) :
    rate k n m ≤ log 2 + cost k n m := by
  have p := full_pos hk n hm
  apply maximal
  intro a b ok
  unfold cost line
  rcases ok with ⟨rfl,rfl⟩|test
  · have g := log_le_log p ((full_le hk n m).trans (by norm_num : (1:ℝ) ≤ 2))
    linarith only [g]
  have w := test.all hk n hm
  have q : exp (log (F k n m) + n*a + m*(-b)) ≤ exp (log 2) := by
    rw [exp_add,exp_add,exp_log p,exp_nat_mul,exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
    exact w
  linarith only [exp_le_exp.mp q]

theorem upper (hk : 0 < k) (n : ℕ) (hm : 0 < m) :
    F k n m ≤ 2 * exp (-(rate k n m)) := by
  rw [← exp_log (by norm_num : (0:ℝ) < 2),← exp_add,← log_le_iff_le_exp (full_pos hk n hm)]
  have hi := upper_cost hk n hm
  unfold cost at hi
  linarith only [hi]

theorem edge (hk : 0 < k) (rt : Root H t) (n : ℕ) (hm : 0 < m) :
    cost k n m ≤ log 2 + (n+5) * log t := by
  have tp := zero_lt_one.trans_le rt.1
  have g := ((sequence hk).geometric rt n).2
  have w := mul_le_mul_of_nonneg_left (half_price hk n hm) (pow_nonneg tp.le (n+5))
  have a : 1 ≤ (2*t^(n+5)) * F k n m := by linarith only [g,w]
  have e : exp 0 ≤ exp (log 2 + ((n:ℝ)+5)*log t + log (F k n m)) := by
    rw [exp_zero,exp_add,exp_add,exp_log (by norm_num : (0:ℝ)<2),
      show (n:ℝ)+5 = ↑(n+5:ℕ) by push_cast; rfl,exp_nat_mul,exp_log tp,exp_log (full_pos hk n hm)]
    exact a
  unfold cost
  linarith only [exp_le_exp.mp e]

theorem nearEdge (k : ℕ) (rt : Root H t) (ep : 0 < ε) :
    ∃ a b, (family k).accepts a b ∧ log t ≤ a + ε := by
  by_cases small : log t ≤ ε
  · exact ⟨0,0,(family k).flat,by simpa using small⟩
  have hi := lt_of_not_ge small
  let a := log t - ε
  have one : 1 < exp a := one_lt_exp_iff.mpr (sub_pos.mpr hi)
  have lt : exp a < t := by
    rw [← exp_log (zero_lt_one.trans_le rt.1),exp_lt_exp]
    exact sub_lt_self _ ep
  have ok := near k rt one lt
  refine ⟨a,-log (1-exp a/t),Or.inr ?_,by unfold a; linarith⟩
  rw [neg_neg,exp_log ok.loss]
  exact ok

#print axioms Test.chord
#print axioms upper
end
end DoubleSix.CapRate
