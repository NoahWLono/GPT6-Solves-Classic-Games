import DoubleSix.RateLimit
import DoubleSix.StakeMatch

/-! A geometric bound with any finite prefactor is equivalent to a
support inequality at integer scores. When true, the prefactor two
always works. In particular every verified two-copy comparison
provides a line below the exact rate. -/
namespace DoubleSix.MatchRate
open DoubleSix.Surface DoubleSix.Contest Real Filter Topology
variable {a b C : ℝ}

def Covers (a b C : ℝ) := ∀ n m : ℕ, 0 < m →
    standard n m * exp (line a b n m) ≤ C

theorem along (n m : ℕ) (live : 0 < m) :
    Tendsto (fun i : ℕ => cost (n*i) (m*i) / i) atTop (𝓝 (rate n m)) := by
  have ip : ∀ᶠ i : ℕ in atTop, 0 < i := eventually_gt_atTop 0
  have ratio' (z : ℕ) : Tendsto (fun i : ℕ => ↑(z*i)/(i:ℝ)) atTop (𝓝 (z:ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ip] with i h
    rw [Nat.cast_mul,mul_div_cancel_right₀ _ (Nat.cast_pos.mpr h).ne']
  exact decay (n:=fun i => n*i) (m:=fun i => m*i) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (ip.mono (fun _ => Nat.mul_pos live)) (ratio' n) (ratio' m)

theorem Covers.line_bound (h : Covers a b C) (n m : ℕ) (live : 0 < m) :
    line a b n m ≤ rate n m := by
  have vanish : Tendsto (fun i : ℕ => log C / i) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have lim := vanish.add (along n m live)
  rw [zero_add] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_gt_atTop 0] with i hi
  have pos := positive (n*i) (Nat.mul_pos live hi)
  have le := log_le_log (mul_pos pos (exp_pos _)) (h (n*i) (m*i) (Nat.mul_pos live hi))
  rw [log_mul pos.ne' (exp_pos _).ne',log_exp,line,Nat.cast_mul,Nat.cast_mul] at le
  change line a b n m ≤ log C / i + cost (n*i) (m*i) / i
  rw [← add_div,le_div_iff₀ (Nat.cast_pos.mpr hi),cost,line]
  linarith only [le]

theorem covers_two (le : ∀ n m : ℕ, 0 < m → line a b n m ≤ rate n m) : Covers a b 2 := by
  intro n m hm
  have h := upper n hm
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans ?_
  rw [mul_assoc,← exp_add]
  exact mul_le_of_le_one_right (by norm_num) (exp_le_one_iff.mpr (by linarith only [le n m hm]))

theorem replace_constant (a b : ℝ) : (∃ C, Covers a b C) ↔ Covers a b 2 := by
  exact ⟨fun ⟨_,h⟩ => covers_two h.line_bound,fun h => ⟨2,h⟩⟩

theorem lower_from_plan {A L : ℝ} (plan : Stakes.CurvePair A L) (n m : ℕ) (hm : 0 < m) :
    (n:ℝ)*log A + (m:ℝ)*log L ≤ rate n m := by
  have cover : Covers (log A) (-log L) 1 := by
    intro i j jp
    have u := plan.price (Stakes.standard (Nat.succ_pos (i+j))) i j
    have pl := plan.pos
    have pa := zero_lt_one.trans plan.up
    have e : line (log A) (-log L) i j = i*log A + j*log L := by unfold line; ring
    rw [e,exp_add,exp_nat_mul,exp_nat_mul,exp_log pa,exp_log pl]
    refine le_trans ?_ u
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one pl.le plan.low (Nat.sub_le j 1)) (pow_nonneg pa.le _))
      (positive _ jp).le
  have w := cover.line_bound n m hm
  unfold line at w
  linarith only [w]

#print axioms replace_constant
#print axioms lower_from_plan
end DoubleSix.MatchRate
