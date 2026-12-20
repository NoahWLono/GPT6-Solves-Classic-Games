import DoubleSix.GaussShift

/-! A uniform preliminary bound with no additive error, at an arbitrarily
small fixed fractional shift on the scale sqrt(t)+|x|. -/
namespace DoubleSix.Heat.Warp
open DoubleSix.Bell DoubleSix.Contest Real
noncomputable section
variable {k n m : ℕ} {σ A d η : ℝ} {h : 1 ≤ σ}

def span (x t : ℝ) := √t + |x|

theorem narrow (law : Band k h A) (pa : 1 ≤ A) (pd : 0 < d) (sd : d ≤ 1/2) :
    ∃ η : ℝ, 0 < η ∧ ∀ n m : ℕ, 0 < n → 0 < m →
      let x := (n:ℝ)-m
      let t := time n m
      span x t / t ≤ η → U h (x+2*d*span x t) t ≤ F k n m := by
  obtain ⟨L,pl,absorb⟩ := absorb_at_scale h pd
  let B := A*(stretch k*L)^2
  have bs := one_le_mul_of_one_le_of_one_le (stretch_one k) pl
  have big : 1 ≤ B := one_le_mul_of_one_le_of_one_le pa (by nlinarith)
  have pp := zero_lt_one.trans_le big
  refine ⟨min 1 ((d/(4*B))^2),by positivity,?_⟩
  intro n m hn hm x t bound
  have pt : 0 < t := by unfold t time; positivity
  have r := sqrt_pos.mpr pt
  let X := span x t
  let w := X/√t
  have pw : 1 ≤ w := (one_le_div r).mpr (le_add_of_nonneg_right (abs_nonneg _))
  have px : 0 < X := by unfold X span; positivity
  have ew : |x/√t| ≤ w := by
    rw [abs_div,abs_of_pos r]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left r.le) r.le
  have st : slack B (X/t) ≤ d := by
    have q := sqrt_le_sqrt (bound.trans (min_le_right _ _))
    rw [sqrt_sq (by positivity)] at q
    exact (le_div_iff₀' (by positivity : 0 < 4*B)).mp q
  obtain ⟨bt,a⟩ := phase_control big pt px
    ((div_le_one pt).mp (bound.trans (min_le_left _ _))) (st.trans sd)
  have t1 := one_le_mul_of_one_le_of_one_le pl pw
  have b1 := one_le_mul_of_one_le_of_one_le (stretch_one k) t1
  have e : A*(stretch k*(L*w))^2 = B*w^2 := by unfold B; ring
  have cmp := (law _ b1 n m hn hm (e.le.trans bt)).1
  rw [e] at cmp
  have shift : tail h (x/√t+d*w) ≤ U h (x+phase (B*w^2) t) t := by
    apply down
    rw [add_div]
    exact add_le_add le_rfl (a.trans (mul_le_mul_of_nonneg_right st (zero_le_one.trans pw)))
  have eps := (stretch_error k (L*w)).trans (absorb w pw)
  have z := room h pw ew pd sd
  have u : U h (x+2*d*span x t) t = tail h (x/√t+2*d*w) := by
    rw [U,add_div]
    congr 2
    unfold w X
    ring
  rw [u]
  linarith only [eps,z,shift.trans cmp]

theorem crude (k : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (1/2 : ℝ)^n ≤ F k n m := by
  let B (i j : ℕ) : ℝ := if i = 0 ∨ j = 0 then 1 else 1 - (1/2:ℝ)^j
  have law : Barrier k B := by
    refine ⟨fun j => by simp [B],?_⟩
    intro i j
    have bound (a b : ℕ) : B a b ≤ 1 := by
      unfold B
      split
      · exact le_rfl
      exact sub_le_self _ (by positivity)
    by_cases e : i = 0 ∨ j = 0
    · exact ⟨1,1,le_rfl,zero_le_one,by norm_num [B,e],fun _ _ _ => bound _ _,fun _ _ _ => bound _ _⟩
    push_neg at e
    let b := 1-(1/2:ℝ)^(j-1)
    have p : 0 ≤ (1/2:ℝ)^(j-1) := by positivity
    have q := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n:=j-1)
    refine ⟨1,b,sub_le_self _ p,sub_nonneg.mpr q,?_,fun _ _ _ => bound _ _,?_⟩
    · have eq : (1/2:ℝ)^j = (1/2:ℝ)^(j-1)*(1/2) := by
        rw [← pow_succ,Nat.sub_add_cancel (by omega)]
      simp only [B,e.1,e.2,or_self,if_false,eq,b]
      linarith
    intro r pr rj
    rw [show B i (j-r) = 1-(1/2:ℝ)^(j-r) by simp [B,e.1,show j-r ≠ 0 by omega]]
    exact sub_le_sub_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) _
  have a : F k m n ≤ B m n := by
    rw [F,if_neg hm.ne',if_neg hn.ne']
    exact law.price _
  simp only [B,hm.ne',hn.ne',or_self,if_false] at a
  linarith only [a,Contest.flip k hn hm]

#print axioms narrow
#print axioms crude
end
end DoubleSix.Heat.Warp
