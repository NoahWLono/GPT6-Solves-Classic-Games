import DoubleSix.DriftCube

/-! Exact residual enclosure and an explicit rate of convergence for
iterates that stay in the checked box. A putative second fixed point
is allowed to distinguish the two orientations of the same board. -/
namespace DoubleSix.Drift
open DoubleSix.Unlimited Finset Filter Topology
noncomputable section
variable {k : ℕ} {j : Bool} {l u x y z h : Node → ℝ} {K e M : ℝ}
variable (c : Checks k j l u h z K)
include c

theorem error (a : Inside k l u x) (b : Inside k l u y)
    (ax : Inside k l u (F j x)) (byy : Inside k l u (F j y))
    (res : ∀ s, activeRow k s → |(x s-F j x s)-(y s-F j y s)| ≤ e) :
    Near k h x y e := by
  classical
  intro s v
  let r (i : Node) := |x i-y i|/h i
  let rows := univ.filter (activeRow k)
  have mem (i : Node) (p : activeRow k i) : i ∈ rows :=
    mem_filter.mpr ⟨mem_univ _,p⟩
  obtain ⟨i,t,hi⟩ := exists_max_image rows r ⟨s,mem _ v⟩
  have g := (mem_filter.mp t).2
  have hp (w : Node) (p : activeRow k w) : 0 < h w :=
    zero_lt_one.trans_le (c.weight w p)
  have d : 0 ≤ r i := div_nonneg (abs_nonneg _) (hp i g).le
  have bound : Near k h x y (r i) := by
    intro w p
    rw [mul_comm]
    exact (div_le_iff₀ (hp w p)).mp (hi w (mem w p))
  have eq : h i*r i = |x i-y i| := by
    rw [mul_comm]; exact div_mul_cancel₀ _ (hp i g).ne'
  have small : r i ≤ e := by
    have ab := abs_add_le ((x i-F j x i)-(y i-F j y i)) (F j x i-F j y i)
    rw [show x i-F j x i-(y i-F j y i)+(F j x i-F j y i) = x i-y i by ring] at ab
    linarith only [ab,eq,shrink c a b ax byy d bound i g,res i g]
  exact (bound s v).trans (mul_le_mul_of_nonneg_left small (hp s v).le)

theorem unique (a : Inside k l u x) (b : Inside k l u y)
    (f : F j x = x) (g : F j y = y) :
    ∀ s, activeRow k s → x s = y s := by
  intro s v
  have r := error c a b (by rwa [f]) (by rwa [g]) (e:=0)
    (by intros;simp [f,g]) s v
  simpa [sub_eq_zero] using r

theorem rate (a : Inside k l u x) (b : Inside k l u y)
    (inv : ∀ w, Inside k l u w → Inside k l u (F j w))
    (big : 1 ≤ M) (peak : ∀ i, activeRow k i → h i ≤ M) (n : ℕ) :
    Near k h ((F j)^[n] x) ((F j)^[n] y) ((1-1/M)^n*(1/K)) := by
  have p : 0 < M := zero_lt_one.trans_le big
  have q : 0 ≤ 1-1/M := sub_nonneg.mpr ((div_le_iff₀ p).mpr (by simpa using big))
  have keep (w : Node → ℝ) (t : Inside k l u w) (m : ℕ) : Inside k l u ((F j)^[m] w) := by
    induction m with
    | zero => exact t
    | succ m ih => rw [Function.iterate_succ_apply'];exact inv _ ih
  induction n with
  | zero =>
    simp only [pow_zero,one_mul,Function.iterate_zero_apply]
    exact narrowDist c a b
  | succ n ih =>
    intro i t
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',pow_succ',mul_assoc,← mul_assoc]
    have d := mul_nonneg (pow_nonneg q n) (div_nonneg zero_le_one c.pos.le)
    have ax := keep x a n
    have byy := keep y b n
    apply (shrink c ax byy (inv _ ax) (inv _ byy) d ih i t).trans
    apply mul_le_mul_of_nonneg_right _ d
    have e : h i/M ≤ 1 := (div_le_iff₀ p).mpr (by simpa using peak i t)
    rw [mul_sub,mul_one,← mul_div_assoc,mul_one]
    linarith

theorem converges (a : Inside k l u x) (b : Inside k l u y)
    (inv : ∀ w, Inside k l u w → Inside k l u (F j w))
    (f : F j y = y) (big : 1 ≤ M) (peak : ∀ i, activeRow k i → h i ≤ M)
    (i : Node) (t : activeRow k i) :
    Tendsto (fun n : ℕ => (F j)^[n] x i) atTop (𝓝 (y i)) := by
  have p : 0 < M := zero_lt_one.trans_le big
  have q : 0 ≤ 1-1/M := sub_nonneg.mpr ((div_le_iff₀ p).mpr (by simpa using big))
  have lim := tendsto_pow_atTop_nhds_zero_of_lt_one q
    (sub_lt_self _ (div_pos zero_lt_one p))
  have squeeze := (lim.mul_const (1/K)).const_mul (h i)
  rw [zero_mul,mul_zero] at squeeze
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) _ squeeze
  intro n
  have r := rate c a b inv big peak n i t
  rw [show (F j)^[n] y = y from Function.IsFixedPt.iterate f n] at r
  rw [Real.dist_eq]
  exact r

#print axioms error
#print axioms unique
#print axioms converges
end
end DoubleSix.Drift
