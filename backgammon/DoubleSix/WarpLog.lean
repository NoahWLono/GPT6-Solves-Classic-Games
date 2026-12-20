import DoubleSix.GaussHazard
import DoubleSix.WarpUniform

/-! Multiplicative control, including rare comeback probabilities. -/
namespace DoubleSix.Heat.Warp
open DoubleSix.Bell DoubleSix.Contest Real
noncomputable section
variable {k n m : ℕ} {C t x y σ a f : ℝ} {h : 1 ≤ σ}

def cubic (n m : ℕ) := |(n:ℝ)-m|^3/(time n m)^2
def risk (k : ℕ) (C : ℝ) (n m : ℕ) :=
  C * (256*(K k)^2 / √(√(time n m)) + 4*cubic n m)

theorem log_square (pt : 1 ≤ t) : (1+log t)^2 ≤ 64*√(√t) := by
  have p := zero_lt_one.trans_le pt
  have q := sqrt_pos.mpr p
  have r := sqrt_pos.mpr q
  have g := log_le_sub_one_of_pos (sqrt_pos.mpr r)
  rw [log_sqrt r.le,log_sqrt q.le,log_sqrt p.le] at g
  have l : 1+log t ≤ 8*√(√(√t)) := by linarith
  have u := pow_le_pow_left₀ (by linarith only [log_nonneg pt] : 0 ≤ 1+log t) l 2
  rwa [mul_pow,sq_sqrt r.le,show (8:ℝ)^2 = 64 by norm_num] at u

theorem polynom (pa : 1 ≤ a) (py : 0 ≤ y) :
    (1+y)*(a+y^2) ≤ 4*a^2+4*y^3 := by
  have g : y^2 ≤ 1+y^3 := by
    rcases le_total y 1 with p|p
    · nlinarith only [p,py,mul_le_mul_of_nonneg_left p py,pow_nonneg py 3]
    linarith only [mul_le_mul_of_nonneg_left p (sq_nonneg y)]
  nlinarith only [g,sq_nonneg (a-y),mul_le_mul_of_nonneg_left pa (zero_le_one.trans pa),pa,
    sq_nonneg (a-1),pow_nonneg py 3]

theorem keep (k : ℕ) (pc : 0 ≤ C) (hn : 0 < n) (hm : 0 < m) :
    let t := time n m
    let x := (n:ℝ)-m
    (1+|deficit n m|)*(fee k C x t/√t) ≤ risk k C n m := by
  intro t x
  let y := |deficit n m|
  have pt : 1 ≤ t := by unfold t time; exact_mod_cast (show 1 ≤ n+m by omega)
  have p := zero_lt_one.trans_le pt
  have r := sqrt_pos.mpr p
  have a : 1 ≤ K k := by unfold K; linarith only [sq_nonneg (D k:ℝ)]
  have q := polynom (one_le_mul_of_one_le_of_one_le a
    (le_add_of_nonneg_right (log_nonneg pt))) (show 0 ≤ y from abs_nonneg _)
  have e : y^2 = x^2/t := by
    unfold y deficit
    rw [sq_abs,div_pow,sq_sqrt p.le]
  have b : y^3/√t = cubic n m := by
    change |x/√t|^3/√t = |x|^3/t^2
    rw [abs_div,abs_of_pos r,div_pow]
    have four : (√t)^3*√t = t^2 := by
      rw [show (√t)^3*√t = ((√t)^2)^2 by ring,sq_sqrt p.le]
    rw [← four]
    field_simp
  have c : √(√t)/√t = 1/√(√t) := by
    rw [div_eq_div_iff r.ne' (sqrt_pos.mpr r).ne',one_mul,← sq,sq_sqrt r.le]
  have u : (1+y)*(K k*(1+log t)+x^2/t) ≤ 256*(K k)^2*√(√t)+4*y^3 := by
    rw [← e]
    linarith only [q,mul_le_mul_of_nonneg_left (log_square pt) (sq_nonneg (K k))]
  have v := div_le_div_of_nonneg_right u r.le
  rw [add_div,mul_div_assoc (256*(K k)^2),mul_div_assoc 4,b,c] at v
  change (1+y)*(fee k C x t/√t) ≤ C*(256*(K k)^2 / √(√t) + 4*cubic n m)
  unfold fee
  convert mul_le_mul_of_nonneg_left v pc using 1 <;> ring

theorem odds (law : Law k h C) (pc : 1 ≤ C) (hn : 0 < n) (hm : 0 < m) :
    let cost := risk k C n m
    |log (F k n m / tail h (deficit n m))| ≤ exp 2 * (cost+cost^2) := by
  intro cost
  let t := time n m
  let x := (n:ℝ)-m
  let a := fee k C x t/√t
  let y := deficit n m
  have pt : 1 ≤ t := by unfold t time; exact_mod_cast (show 1 ≤ n+m by omega)
  have p := zero_le_one.trans pc
  have pa : 0 ≤ a := div_nonneg (fee_nonneg k p x pt) (sqrt_nonneg _)
  obtain ⟨l,u⟩ := bounded law hn hm
  refine (log_shift h pa l u).trans ?_
  have bound : (1+|y|)*a ≤ cost := keep k p hn hm
  have e : a ≤ cost := by linarith only [bound,mul_nonneg (abs_nonneg y) pa]
  change exp 2*(1+(|y|+a))*a ≤ exp 2*(cost+cost^2)
  linarith only [mul_le_mul_of_nonneg_left bound (exp_pos 2).le,
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pa e 2) (exp_pos 2).le]

#print axioms odds
end
end DoubleSix.Heat.Warp
