import DoubleSix.StakeGrowth
import Mathlib.Data.Real.Archimedean

/-! The limiting ratio solves 2 R^2 = R + 2. For any higher rational
ratio, construct a base strictly greater than one and a finite ladder.
There is no bound on checker positions in this calculation. -/
namespace DoubleSix.Stakes

variable {R : ℝ} {V U N : ℕ}

theorem parameters (hr : 1 < R) (root : 1 < (R-1/2)*R) :
    ∃ r d e, Rates r d e ∧ r < R ∧ 0 < e := by
  have rp : 0 < R := zero_lt_one.trans hr
  have room : max (1/2) (1/R) < min 1 (R-1/2) := by
    rw [max_lt_iff,lt_min_iff,lt_min_iff]
    refine ⟨⟨by norm_num, by linarith⟩,
      (div_lt_iff₀ rp).mpr (by rwa [one_mul]),(div_lt_iff₀ rp).mpr root⟩
  obtain ⟨d,lo,hi⟩ := exists_between room
  rw [max_lt_iff] at lo
  rw [lt_min_iff] at hi
  have dp : 0 < d := by linarith only [lo.1]
  have gap : max (1/d) (d+1/2) < R :=
    max_lt ((div_lt_iff₀ dp).mpr (by rw [mul_comm]; exact (div_lt_iff₀ rp).mp lo.2))
      (by linarith only [hi.2])
  obtain ⟨r,lo',top⟩ := exists_between gap
  rw [max_lt_iff] at lo'
  have h := (div_lt_iff₀ dp).mp lo'.1
  let e := min 1 (min (r*d-1) (r-d-1/2))
  have a : e ≤ 1 := min_le_left _ _
  have b : e ≤ r*d-1 := le_trans (min_le_right _ _) (min_le_left _ _)
  have c : e ≤ r-d-1/2 := le_trans (min_le_right _ _) (min_le_right _ _)
  have p : 0 < e :=
    lt_min zero_lt_one (lt_min (sub_pos.mpr h) (by linarith only [lo'.2]))
  exact ⟨r,d,e,⟨p.le,a,lo.1.le,hi.1.le,by linarith only [b],by linarith only [c]⟩,top,p⟩

theorem budget {r : ℝ} (h : r*V < U) (N : ℕ) :
    ∃ M : ℝ, 0 < M ∧ 5*(V:ℝ)*N ≤ M ∧ r*V*(M+U*N) ≤ (U:ℝ)*(M-V*N) := by
  let b := (1+r)*U*V*N/((U:ℝ)-r*V)
  let M := max 1 (max b (5*(V:ℝ)*N))
  have l : 1 ≤ M := le_max_left _ _
  have t : b ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have u : 5*(V:ℝ)*N ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have w := (div_le_iff₀ (sub_pos.mpr h)).mp t
  exact ⟨M,zero_lt_one.trans_le l,u,by linarith only [w]⟩

def GeometricPlan (U V : ℕ) (q : ℝ) : Prop :=
  1 < q ∧ q^(V*6) ≤ 2 ∧ Plan (fun j => q^(V*j)) (fun j => 1/q^(U*j)) 1 1 1 2

theorem build {r d e M : ℝ} (rates : Rates r d e)
    {n : ℕ} (hn : 0 < n) (time : 1 ≤ d+n*e) (cap : 6*4^n ≤ N)
    (h : 0 < M) (size : 5*(V:ℝ)*N ≤ M)
    (room : r*V*(M+U*N) ≤ (U:ℝ)*(M-V*N)) :
    GeometricPlan U V ((M+1)/M) := by
  let q := (M+1)/M
  have exact_q : q*M=M+1 := div_mul_cancel₀ _ h.ne'
  have b := exponential h exact_q size room
  have six : 6 ≤ N :=
    (Nat.le_mul_of_pos_right 6 (Nat.pow_pos (by decide : 0<4))).trans cap
  have price := (b.win 6 (by decide) six).2
  have cost := (b.up six).trans b.small
  refine ⟨(lt_div_iff₀ h).mpr (by linarith),?_,b.start rates hn cap time⟩
  change q^(V*6) ≤ 2
  linarith only [cost,price]

theorem possibility (hv : 0 < V) (h : (1:ℝ) < U/(V:ℝ))
    (root : 1 < ((U:ℝ)/V - 1/2)*((U:ℝ)/V)) : ∃ q : ℝ, GeometricPlan U V q := by
  obtain ⟨r,d,e,rates,lt,pos⟩ := parameters h root
  obtain ⟨n,m⟩ := exists_nat_gt (1/e)
  have inc := (div_lt_iff₀ pos).mp m
  have hn : 0 < n := Nat.cast_pos.mp ((one_div_pos.mpr pos).trans m)
  have time : 1 ≤ d+n*e := by linarith only [inc,rates.lo]
  obtain ⟨M,m0,size,room⟩ := budget ((lt_div_iff₀ (Nat.cast_pos.mpr hv)).mp lt) (6*4^n)
  exact ⟨_,build rates hn time le_rfl m0 size room⟩

theorem example_129 : ∃ q : ℝ, GeometricPlan 129 100 q :=
  possibility (by decide) (by norm_num) (by norm_num)

#print axioms possibility
#print axioms example_129
end DoubleSix.Stakes
