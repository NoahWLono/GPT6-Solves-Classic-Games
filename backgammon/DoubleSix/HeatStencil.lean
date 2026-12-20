import DoubleSix.HeatScale
import DoubleSix.HeatUniform
import DoubleSix.GaussDecay

/-! Replace the quadratic single-game expansion by an exactly
neutral payment. Far out in the tails it is enough to use only
the linear term. Gaussian decay contains the omitted term. -/
namespace DoubleSix.Heat
open DoubleSix.Cell DoubleSix.Bell DoubleSix.Coordinate Real
noncomputable section

variable {σ δ s y w v : ℝ} {k j : ℕ} {h : 1 ≤ σ}

def cut (δ w : ℝ) := if |w| ≤ δ then w else 0
def radiusTerm (σ y s : ℝ) := s*y/(2*σ)
def localPrize (h : 1 ≤ σ) (s y w : ℝ) : Prize :=
  fun p j => s*density h y * test w σ p j + tail h y
def cost (h : 1 ≤ σ) (k : ℕ) (δ : ℝ) := budget h * (2*(D k:ℝ)^2) / δ

theorem neutral_prize (good : Stable k σ δ) (ps : 0 ≤ s) (y w : ℝ) :
    H k (localPrize h s y (cut δ w)) = tail h y := by
  have sm : |cut δ w| ≤ δ := by
    unfold cut
    split
    · assumption
    rw [abs_zero]
    exact good.1.le
  let u : Units := ⟨s*density h y,tail h y,mul_nonneg ps (density_pos h _).le⟩
  change H k (fun p j => u.eval (test (cut δ w) σ p j)) = _
  rw [affine,good.2 _ sm]
  simp [u,Units.eval]

theorem weak (δ : ℝ) (w : ℝ) : |w-cut δ w| *δ ≤ |w|^2 := by
  unfold cut
  split
  · simpa using sq_nonneg |w|
  next p =>
    rw [sub_zero,sq]
    exact mul_le_mul_of_nonneg_left (le_of_not_ge p) (abs_nonneg _)

theorem controlled (high : σ ≤ D k) (d : 0 < δ) (ps : 0 ≤ s)
    (p : Bool) (dj : j ≤ D k) (y : ℝ) :
    let w := radiusTerm σ y s
    |localPrize h s y (cut δ w) p j - localPrize h s y w p j| ≤ cost h k δ*s^3 := by
  intro w
  have r : |w| ≤ s*|y| := by
    have e : 0 < 2*σ := by linarith
    unfold w radiusTerm
    rw [abs_div,abs_mul,abs_of_nonneg ps,abs_of_pos e]
    exact div_le_self (by positivity) (by linarith)
  have g := (weak δ w).trans (pow_le_pow_left₀ (abs_nonneg _) r 2)
  have u : |(j:ℝ)^2-σ*j| ≤ 2*(D k:ℝ)^2 := by
    have l : (j:ℝ) ≤ D k := by exact_mod_cast dj
    have pos := zero_lt_one.trans_le h
    have a := pow_le_pow_left₀ (Nat.cast_nonneg (α:=ℝ) j) l 2
    have b := mul_le_mul high l (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    rw [abs_le]
    constructor <;> linarith only [a,b,mul_nonneg pos.le (Nat.cast_nonneg (α:=ℝ) j),
      sq_nonneg (j:ℝ),sq_nonneg (D k:ℝ)]
  have hd := density_pos h y
  have e : localPrize h s y (cut δ w) p j - localPrize h s y w p j =
      s*density h y * ((cut δ w-w)*((j:ℝ)^2-σ*j)) := by
    unfold localPrize test
    ring
  rw [e,abs_mul,abs_of_nonneg (mul_nonneg ps hd.le),abs_mul,abs_sub_comm (cut δ w),
    cost,div_mul_eq_mul_div,le_div_iff₀ d]
  calc
    _ = (|w-cut δ w| *δ) * |(j:ℝ)^2-σ*j| * (s*density h y) := by ring
    _ ≤ (s*|y|)^2 * (2*(D k:ℝ)^2) * (s*density h y) :=
      mul_le_mul_of_nonneg_right (mul_le_mul g u (abs_nonneg _) (sq_nonneg _))
        (mul_nonneg ps hd.le)
    _ = density h y * |y|^2 * (2*(D k:ℝ)^2*s^3) := by ring
    _ ≤ budget h * (2*(D k:ℝ)^2*s^3) :=
      mul_le_mul_of_nonneg_right (moment_two h y) (by positivity)
    _ = _ := by ring

#print axioms neutral_prize
#print axioms controlled
end
end DoubleSix.Heat
