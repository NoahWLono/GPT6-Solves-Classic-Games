import DoubleSix.CashLine
import DoubleSix.CapSequence

/-! Effective bounds for personal stake caps and both subsequences
of the ordinary money cap at every owned position. -/
namespace DoubleSix.Cash
open DoubleSix.Unlimited
open DoubleSix.Personal (normalized)
noncomputable section

theorem opposite_steps (j : Bool) (n : ℕ) :
    (step (Board.table j) true)^[n] initial =
      -((F j)^[n] (fun _ => 4)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' (F j),ih,← Board.compiled]
    exact funext fun s => exchange false _ _

theorem capped_floor (j i : Bool) (n : ℕ) (s : Node) :
    ordinary (Board.table j) i n s ≤ signed i (normalized i j n s) := by
  cases i
  · rw [ordinary,Board.compiled]
    have h : Monotone (F j) := by rw [← Board.compiled];exact increasing _ _
    have u : initial ≤ (fun _ : Node => (-3:ℝ)) := fun _ => by norm_num [initial]
    exact (h.iterate n u s).trans (Personal.finite_bounds false j n s).1
  rw [ordinary,opposite_steps]
  have h : Monotone (F j) := by rw [← Board.compiled];exact increasing _ _
  have u : (fun _ : Node => (3:ℝ)) ≤ (fun _ => 4) := fun _ => by norm_num
  exact neg_le_neg ((Personal.finite_bounds true j n s).2.trans (h.iterate n u s))

namespace Pivot.Whole
open DoubleSix.Enumerate (Fifteen)
open Code CapParity Filter Topology
variable (j : Bool) (size : Fifteen) (i : Bool)

def rate (N : ℕ) : ℚ := 1-toll N/7
def error (N n : ℕ) : ℚ := 7*rate N^(n-N)

theorem rate_cast : (rate (index j size i) : ℝ) = (w j size i).decay := by
  simp only [rate,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
  rfl

theorem low (n : ℕ) (s : Node) : signed i (normalized i j n s) ≤ ref j i s := by
  cases i
  · exact (Personal.extremal_bound j (original j).least.1 n s).1
  exact neg_le_neg (Personal.extremal_bound j (original j).greatest.1 n s).2

theorem personal_error (n : ℕ) (s : Node) :
    0 ≤ (value j size i s : ℝ) - signed i (normalized i j n s) ∧
    (value j size i s : ℝ) - signed i (normalized i j n s) ≤ (error (index j size i) n : ℝ) := by
  have e : (value j size i s : ℝ) = ref j i s := congrFun (real_value j size i) s
  refine ⟨sub_nonneg.mpr ((low j i n s).trans_eq e.symm),?_⟩
  have hi := fun u => (abs_le.mp ((compute j size i).verified (applies j size i) |>.inside u)).2
  have lo : initial ≤ (w j size i).v := rise (Board.table j) i (Nat.zero_le (index j size i))
  rw [error,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat,rate_cast]
  by_cases h : index j size i ≤ n
  · have u := (w j size i).effective lo hi (n-index j size i) s
    have m : (w j size i).n + (n-index j size i) = n := Nat.add_sub_of_le h
    rw [m] at u
    exact (sub_le_sub le_rfl (capped_floor j i n s)).trans u
  rw [Nat.sub_eq_zero_of_le (le_of_not_ge h),pow_zero,mul_one]
  have l : initial ≤ ordinary (Board.table j) i n :=
    ordinary_inc (Board.certificate j) i (Nat.zero_le n)
  have t : -4 ≤ signed i (normalized i j n s) := (l s).trans (capped_floor j i n s)
  exact sub_le_iff_le_add.mpr ((hi s).trans (by linarith))

theorem ordinary_cap (s : Node) (owner : Bool) (n : ℕ)
    (end_owner : last owner n = i) :
    0 ≤ (value j size i (loc s owner) : ℝ) - signed i (fromOwned j s owner n) ∧
    (value j size i (loc s owner) : ℝ) - signed i (fromOwned j s owner n) ≤
      (error (index j size i) n : ℝ) := by
  rw [from_eq,end_owner]
  exact personal_error _ _ _ _ _

theorem decays (N : ℕ) :
    Tendsto (fun n => (error N n : ℝ)) atTop (𝓝 0) := by
  have b := falls (Nat.zero_le N)
  change (toll N : ℝ) ≤ toll 0 at b
  norm_num [toll] at b
  have p : (0:ℝ) ≤ rate N := by
    simp only [rate,toll,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat]
    rw [one_div]
    linarith
  have l : (rate N : ℝ) < 1 := by
    simp only [rate,Rat.cast_sub,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat]
    linarith [toll_pos N]
  have u : Tendsto (fun n : ℕ => n-N) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (m+N)] with n nn
    omega
  simpa only [Function.comp_def,error,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_pow,mul_zero] using
    ((tendsto_pow_atTop_nhds_zero_of_lt_one p l).comp u).const_mul 7

#print axioms ordinary_cap
#print axioms personal_error
#print axioms decays
end Pivot.Whole
end
end DoubleSix.Cash
