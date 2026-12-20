import DoubleSix.HeatInduction

/-! A uniform normal approximation from the local defect.
There is no restriction to paths that remain away from Crawford. -/
namespace DoubleSix.Heat
open DoubleSix.Contest Real Filter Topology
noncomputable section
variable {σ C a ε : ℝ} {h : 1 ≤ σ} {k N n m : ℕ}

theorem displace (h : 1 ≤ σ) (M : ℕ) (pos : 0 < ε) :
    ∃ a : ℝ, 0 ≤ a ∧ ∀ n m : ℕ, 0 < n → m ≤ M → shifted h a n m ≤ ε := by
  obtain ⟨b,e⟩ := eventually_atTop.1 ((Bell.decays h).eventually (gt_mem_nhds pos))
  refine ⟨2*M + b^2,by positivity,?_⟩
  intro n m hn le
  have hi : (m:ℝ) ≤ M := by exact_mod_cast le
  have pt : 0 < time n m := by unfold time; positivity
  have d : b ≤ ((n:ℝ)-m+(2*M+b^2))/√(time n m) := by
    rw [le_div_iff₀ (sqrt_pos.mpr pt)]
    have p := sq_sqrt pt.le
    unfold time at *
    linarith only [hi,p,sq_nonneg (√((n:ℝ)+m)-b),sq_nonneg b,sq_nonneg (√((n:ℝ)+m))]
  exact (Bell.down h d).trans ((e b le_rfl).le)

theorem compare (law : Local k h C N) (p : 0 ≤ C) (pos : 0 < ε) :
    ∃ a : ℝ, 0 ≤ a ∧ ∃ M : ℕ, ∀ n m, 0 < n → 0 < m → M ≤ n+m →
      shifted h a n m ≤ F k n m + 2*ε := by
  obtain ⟨B,e⟩ := edge k pos
  obtain ⟨R,r⟩ := eventually_small (show 0 ≤ 2*C by positivity) pos
  let M := N+B+D k+R
  obtain ⟨a,pa,d⟩ := displace h (M+D k) pos
  have bigger : Local k h C M := by
    intro x t hi
    exact law x t (le_trans (by exact_mod_cast (show N ≤ M by unfold M; omega)) hi)
  have side : ∀ n m, 0 < n → 0 < m → M ≤ n+m →
      (n ≤ D k ∨ m ≤ M+D k) → Lower k h a C ε n m := by
    intro n m hn hm hi small
    have g : reserve C (time n m) ≤ ε :=
      r _ (cast_time.mpr (by unfold M at hi; omega)) (by unfold time; positivity)
    unfold Lower
    rcases small with l|l
    · have f : shifted h a n m ≤ 1 := Bell.one h _
      linarith only [f,g,e n m hn l (by unfold M at hi; omega) hm]
    linarith only [g,d n m hn l,(interval k hn hm).1]
  refine ⟨a,pa,M,?_⟩
  intro n m hn hm t
  have b := induction bigger p side hn hm t
  exact le_trans (le_add_of_nonneg_right (show 0 ≤ reserve C (time n m) by
    unfold reserve; positivity)) b

theorem unilateral (law : Local k h C N) (p : 0 ≤ C) (pos : 0 < ε) :
    ∃ M : ℕ, ∀ n m, 0 < n → 0 < m → M ≤ n+m → shifted h 0 n m ≤ F k n m + ε := by
  have tiny : 0 < ε / 3 := by linarith
  obtain ⟨a,pa,B,b⟩ := compare law p tiny
  obtain ⟨R,r⟩ := eventually_small (mul_nonneg (Bell.coef_pos h).le pa) tiny
  refine ⟨B+R,?_⟩
  intro n m hn hm t
  have pt : 0 < time n m := by unfold time; positivity
  have e : shifted h 0 n m ≤ shifted h a n m + (Bell.coef h * a)/√(time n m) := by
    let x := (n:ℝ)-m
    have y := Bell.lip h (div_le_div_of_nonneg_right
      (show x+0 ≤ x+a by linarith) (sqrt_nonneg (time n m)))
    rw [← sub_div,show x+a-(x+0)=a by ring,← mul_div_assoc] at y
    exact y
  linarith only [e,b n m hn hm (by omega),r _ (cast_time.mpr (by omega : R ≤ n+m)) pt]

theorem symmetric (h : 1 ≤ σ) (n m : ℕ) :
    shifted h 0 n m + shifted h 0 m n = 1 := by
  simp only [shifted,U,time,add_zero]
  rw [add_comm (m:ℝ),← neg_sub (n:ℝ) (m:ℝ),neg_div]
  exact Bell.flip h _

def Normal (k : ℕ) (h : 1 ≤ σ) := ∀ ε : ℝ, 0 < ε → ∃ M : ℕ,
  ∀ n m, 0 < n → 0 < m → M ≤ n+m →
    |F k n m - Bell.tail h (((n:ℝ)-m)/√((n:ℝ)+m))| ≤ ε

theorem uniform (law : Local k h C N) (p : 0 ≤ C) : Normal k h := by
  intro ε pos
  obtain ⟨M,e⟩ := unilateral law p pos
  refine ⟨M,?_⟩
  intro n m hn hm t
  have abs : |F k n m - shifted h 0 n m| ≤ ε := by
    rw [abs_le]
    constructor
    · linarith only [e n m hn hm t]
    linarith only [symmetric h n m,Contest.flip k hn hm,e m n hm hn (by omega)]
  simpa only [shifted,U,time,add_zero] using abs

#print axioms uniform
end
end DoubleSix.Heat
