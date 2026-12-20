import DoubleSix.RateMesh
import DoubleSix.ExpCard

/-! Uniform error bound on the support function from a single mesh.
All price powers on the explicit mesh are rational. -/
namespace DoubleSix.MatchRate
open DoubleSix.Surface DoubleSix.Exponential Real

variable {q x y : ℝ} {I B h k : ℕ}

theorem Mesh.upper (mesh : Mesh q I B h) (px : 0 ≤ x) (py : 0 ≤ y) :
    rate x y ≤ approx mesh x y + 3*log q*x := by
  have d := log_pos mesh.base
  have floor : 0 ≤ approx mesh x y := nn mesh.familyOf px py
  have room := mul_nonneg d.le px
  by_cases leader : x ≤ y
  · rw [zero px py (leader.trans (le_mul_of_one_le_left py Tilt.start))]
    linarith only [floor,room]
  apply maximal
  intro a b ok
  have pb := (family.box ok).2.2
  by_cases small : a ≤ 2*log q
  · unfold line
    linarith only [floor,room,mul_nonneg pb py,mul_le_mul_of_nonneg_right small px]
  rcases ok with ⟨rfl,_⟩|test
  · exact False.elim (small (by linarith only [d]))
  obtain ⟨i,j,g,win,loss⟩ := mesh.snap test (lt_of_not_ge small)
  have inc : mesh.familyOf.accepts (i*log q) (j*log q) := Or.inr ⟨i,j,g,rfl,rfl⟩
  have below : line (i*log q) (j*log q) x y ≤ approx mesh x y := (face inc).price x y px py
  unfold line at *
  linarith only [below,mul_le_mul_of_nonneg_right win px,mul_le_mul_of_nonneg_right loss py,
    mul_le_mul_of_nonneg_left (le_of_not_ge leader) d.le]

def baseQ (k : ℕ) : ℚ := 1+1/(k:ℚ)
def limit (k : ℕ) := (k*(6*boardLimit+1)).log2+1

theorem baseQ_real (k : ℕ) : (baseQ k : ℝ) = 1+1/(k:ℝ) := by
  simp [baseQ]

theorem meshParameters (kp : 0 < k) :
    1 < (baseQ k : ℝ) ∧ 2 ≤ (baseQ k : ℝ)^k ∧
    ((baseQ k : ℝ)^(k*k))⁻¹ ≤ 1-(baseQ k : ℝ)⁻¹ := by
  rw [baseQ_real]
  have pk := (Nat.cast_pos.mpr kp : (0:ℝ) < k)
  have inv : (0:ℝ) < 1/k := by positivity
  have one : (1:ℝ) < 1+1/k := lt_add_of_pos_right _ inv
  have large : (2:ℝ) ≤ (1+1/(k:ℝ))^k := by
    have up := one_add_mul_le_pow (show (-2:ℝ) ≤ 1/k by linarith only [inv]) k
    rw [mul_one_div,div_self pk.ne'] at up
    linarith only [up]
  refine ⟨one,large,?_⟩
  have many : (k:ℝ)+1 ≤ 2^k := by exact_mod_cast (Nat.lt_two_pow_self : k < 2^k)
  have bound := many.trans (pow_le_pow_left₀ (by norm_num) large k)
  rw [← pow_mul] at bound
  rw [← one_div]
  refine (one_div_le_one_div_of_le (by positivity : (0:ℝ)<k+1) bound).trans ?_
  · have eq : 1/((k:ℝ)+1) = 1-(1+1/(k:ℝ))⁻¹ := by
      field_simp
    exact eq.le

theorem reach_size {N : ℕ} (one : 1 ≤ q) (large : 2 ≤ q^k) (room : k*(6*N+1) ≤ 2^h) :
    2*36^N ≤ q^(2^h:ℕ) := by
  have p := pow_le_pow_right₀ one room
  rw [pow_mul] at p
  refine le_trans ?_ ((pow_le_pow_left₀ (by norm_num) large (6*N+1)).trans p)
  rw [pow_succ',pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) N) (by norm_num)

theorem grid (kp : 0 < k) : Mesh (baseQ k) k (k*k) (limit k) := by
  obtain ⟨one,win,loss⟩ := meshParameters kp
  exact ⟨one,win,loss,cutoff one.le (Nat.succ_pos _) (reach_size one.le win Nat.lt_log2_self.le)⟩

#print axioms Mesh.upper
#print axioms grid
end DoubleSix.MatchRate
