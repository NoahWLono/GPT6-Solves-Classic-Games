import DoubleSix.WarpOuter

/-! A supershift large enough outside the narrow cone. Where this test
does not settle a score, the rescaling of each point award is small. -/
namespace DoubleSix.Heat.Warp
open DoubleSix.Bell DoubleSix.Contest Real
noncomputable section
variable {k n m : ℕ} {σ C A d η x t : ℝ} {h : 1 ≤ σ}

def K (k : ℕ) : ℝ := 1+8*(D k:ℝ)^2
def fee (k : ℕ) (C x t : ℝ) := C*(K k*(1+log t) + x^2/t)
def slope (x t : ℝ) := 1/√t+|x/t|

theorem fee_min (k : ℕ) (pc : 0 ≤ C) (x : ℝ) (pt : 1 ≤ t) :
    C * (span x t)^2 ≤ 2 * fee k C x t * t := by
  have t0 := zero_lt_one.trans_le pt
  have a : 1 ≤ K k := by unfold K; linarith only [sq_nonneg (D k:ℝ)]
  have p := one_le_mul_of_one_le_of_one_le a (le_add_of_nonneg_right (log_nonneg pt))
  have e : (span x t)^2 ≤ 2*(K k*(1+log t)+x^2/t)*t := by
    rw [mul_assoc,add_mul,div_mul_cancel₀ _ t0.ne',span]
    nlinarith only [sq_sqrt t0.le,sq_abs x,sq_nonneg (√t-|x|),mul_le_mul_of_nonneg_right p t0.le]
  unfold fee
  linarith only [mul_le_mul_of_nonneg_left e pc]

theorem fee_nonneg (k : ℕ) (pc : 0 ≤ C) (x : ℝ) (pt : 1 ≤ t) : 0 ≤ fee k C x t := by
  have t0 := zero_lt_one.trans_le pt
  have a := log_nonneg pt
  unfold fee K
  positivity

theorem slope_eq (x : ℝ) (pt : 0 < t) : slope x t = span x t / t := by
  rw [slope,span,add_div,abs_div,abs_of_pos pt]
  have r := sqrt_pos.mpr pt
  congr 1
  field_simp

theorem tiny (pc : 1 ≤ C) (pt : 1 ≤ t) (small : fee k C x t ≤ 2*d*span x t) :
    C*slope x t ≤ 4*d ∧ fee k C x t/t ≤ 2*d*slope x t := by
  have a := zero_lt_one.trans_le pt
  have q := fee_min k (zero_le_one.trans pc) x pt
  have p : 0 < span x t := by unfold span; positivity
  rw [slope_eq x a]
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ a]
    apply le_of_mul_le_mul_right _ p
    linarith only [q,mul_le_mul_of_nonneg_right small a.le]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right small a.le

theorem rare (h : 1 ≤ σ) (k : ℕ) (hn : 0 < n) (hm : 0 < m)
    (a : ℝ) (big : 2*σ*time n m ≤ a) : U h a (time n m) ≤ F k n m := by
  let t := time n m
  have nt : (n:ℝ) ≤ t := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have pt : 0 < t := by unfold t time; positivity
  have ps := zero_lt_one.trans_le h
  have g : 2*σ*t ≤ a := big
  have p := lt_of_lt_of_le (by positivity) g
  have z : t ≤ (a/√t)^2/(2*σ) := by
    rw [le_div_iff₀ (by positivity),div_pow,sq_sqrt pt.le,le_div_iff₀ pt]
    have e := pow_le_pow_left₀ (by positivity) g 2
    have r : 1 ≤ 2*σ := by linarith
    linarith only [e,mul_le_mul_of_nonneg_right r (by positivity : 0 ≤ 2*σ*t^2)]
  have e := tail_upper h (div_nonneg p.le (sqrt_nonneg t))
  have w : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [add_one_le_exp 1])
  have b : exp (-t) ≤ (1/2:ℝ)^n := by
    have r := exp_le_exp.mpr (neg_le_neg nt)
    rw [show -(n:ℝ) = n*(-1:ℝ) by ring,exp_nat_mul] at r
    exact r.trans (pow_le_pow_left₀ (exp_pos _).le w _)
  exact e.trans ((half_le_self (exp_pos _).le).trans
    ((exp_le_exp.mpr (neg_le_neg z)).trans (b.trans (crude k hn hm))))

theorem outside (law : Band k h A) (pa : 1 ≤ A) (pd : 0 < d) (sd : d ≤ 1/2) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ C ≥ B, ∀ n m : ℕ, 0 < n → 0 < m →
      let x := (n:ℝ)-m
      let t := time n m
      2*d*span x t ≤ fee k C x t → U h (x+fee k C x t) t ≤ F k n m := by
  obtain ⟨u,pu,small⟩ := narrow law pa pd sd
  let B := 1+2*(2*σ+1)/u^2
  have ps := zero_lt_one.trans_le h
  have pb : 1 ≤ B := le_add_of_nonneg_right (by positivity)
  refine ⟨B,pb,?_⟩
  intro C bc n m hn hm x t g
  have pt : 1 ≤ t := (show (1:ℝ) ≤ n by exact_mod_cast hn).trans
    (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have q := zero_lt_one.trans_le pt
  by_cases e : span x t / t ≤ u
  · exact le_trans (down h (div_le_div_of_nonneg_right (add_le_add_left g x) (sqrt_nonneg _)))
      (small n m hn hm e)
  have p := zero_lt_one.trans_le (pb.trans bc)
  have l : u*t ≤ span x t := ((lt_div_iff₀ q).mp (lt_of_not_ge e)).le
  have m0 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) l 2) p.le
  have m1 : 2*(2*σ+1) ≤ C*u^2 := (div_le_iff₀ (by positivity)).mp
    ((le_add_of_nonneg_left zero_le_one).trans bc)
  have r : (2*σ+1)*t ≤ fee k C x t := by
    apply le_of_mul_le_mul_right _ q
    linarith only [mul_le_mul_of_nonneg_right m1 (sq_nonneg t),m0,fee_min k p.le x pt]
  have l : -t ≤ x := by unfold x t time; linarith only [Nat.cast_nonneg (α:=ℝ) n]
  exact rare h k hn hm _ (by change 2*σ*t ≤ x+_; linarith only [r,l])

#print axioms outside
end
end DoubleSix.Heat.Warp
