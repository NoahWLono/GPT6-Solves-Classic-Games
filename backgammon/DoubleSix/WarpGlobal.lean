import DoubleSix.WarpLocal

/-! Two-sided bounds using only a horizontal shift, valid at every
positive score. The constant depends on the common cube limit. -/
namespace DoubleSix.Heat.Warp
open DoubleSix.Bell DoubleSix.Contest DoubleSix.Rational Real
noncomputable section
variable {k n m : ℕ} {σ A C x t : ℝ} {h : 1 ≤ σ}

def Above (k : ℕ) (h : 1 ≤ σ) (C : ℝ) (n m : ℕ) :=
  target k h C ((n:ℝ)-m) (time n m) ≤ F k n m

theorem descent (hn : D k < n) (hm : D k < m)
    (step : target k h C ((n:ℝ)-m) (time n m) ≤ H k (next k h C ((n:ℝ)-m) (time n m)))
    (win : ∀ j, 0 < j → j ≤ D k → Above k h C (n-j) m)
    (loss : ∀ j, 0 < j → j ≤ D k → Above k h C n (m-j)) :
    Above k h C n m := by
  rw [Above,dynamic k hn hm]
  refine step.trans (mono ?_)
  intro p j pj dj
  obtain ⟨w,l,_,_⟩ := step_time hn hm j pj dj
  cases p
  · have a := win j pj dj
    rw [Above,w,Nat.cast_sub (by omega : j ≤ n),
      show (n:ℝ)-j-m = (n:ℝ)-m-j by ring] at a
    exact a
  have a := loss j pj dj
  rw [Above,l,Nat.cast_sub (by omega : j ≤ m),
    show (n:ℝ)-((m:ℝ)-j) = (n:ℝ)-m- -(j:ℝ) by ring] at a
  exact a

theorem all (law : Band k h A) (pa : 1 ≤ A) (good : ∃ δ, Stable k σ δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n m, 0 < n → 0 < m → Above k h C n m := by
  obtain ⟨δ,st⟩ := good
  obtain ⟨N,_,win⟩ := compare h st
  let d := min (δ/8) (1/(400*((D k:ℝ)+1)))
  have dp := st.1
  have pd : 0 < d := by unfold d; positivity
  have small : 8*d ≤ δ := by linarith only [show d ≤ δ/8 from min_le_left _ _]
  have cap : 4*d*((D k:ℝ)+1) ≤ 1/100 := by
    have t : d ≤ 1/(400*((D k:ℝ)+1)) := min_le_right _ _
    linarith only [(le_div_iff₀ (by positivity)).mp t]
  have sd : d ≤ 1/2 := by
    linarith only [cap,mul_nonneg pd.le (Nat.cast_nonneg (α:=ℝ) (D k))]
  obtain ⟨B,pb,exterior⟩ := outside law pa pd sd
  let C := max B (32*N)
  have pc : 1 ≤ C := pb.trans (le_max_left _ _)
  refine ⟨C,pc,?_⟩
  suffices aux : ∀ S n m : ℕ, n+m < S → 0 < n → 0 < m → Above k h C n m from
    fun n m => aux _ n m (Nat.lt_succ_self _)
  intro S
  induction S with
  | zero => intros; omega
  | succ S ih =>
    intro n m lt hn hm
    let t := time n m
    let x := (n:ℝ)-m
    have pt : 1 ≤ t := (show (1:ℝ) ≤ n by exact_mod_cast hn).trans
      (le_add_of_nonneg_right (Nat.cast_nonneg _))
    by_cases big : 2*d*span x t ≤ fee k C x t
    · exact exterior C (le_max_left _ _) n m hn hm big
    have w := chart pc pt pd (le_of_not_ge big) cap
    have tiny : slope x t*((D k:ℝ)+1) ≤ 1/100 := (mul_le_mul_of_nonneg_right
      w.first (by positivity : 0 ≤ (D k:ℝ)+1)).trans cap
    obtain ⟨dt,a,v⟩ := covers (k:=k) (zero_lt_one.trans_le pt) tiny
    have l := (abs_le.mp a).1
    have r := (abs_le.mp a).2
    unfold x at l r
    unfold t time at l r v
    have i : D k < n := by exact_mod_cast (show (D k:ℝ) < n by linarith only [l,v])
    have j : D k < m := by exact_mod_cast (show (D k:ℝ) < m by linarith only [r,v])
    refine descent i j (win C (4*d) x t (le_max_right _ _) (by linarith only [small]) dt w)
      (fun j pj dj => ih _ _ (by omega) (by omega) hm)
      (fun j pj dj => ih _ _ (by omega) hn (by omega))

def Law (k : ℕ) (h : 1 ≤ σ) (C : ℝ) :=
  ∀ n m : ℕ, 0 < n → 0 < m →
    let x := (n:ℝ)-m
    let t := time n m
    let a := fee k C x t
    U h (x+a) t ≤ F k n m ∧ F k n m ≤ U h (x-a) t

theorem law (b : Band k h A) (pa : 1 ≤ A) (good : ∃ δ, Stable k σ δ) :
    ∃ C : ℝ, 1 ≤ C ∧ Law k h C := by
  obtain ⟨C,pc,g⟩ := all b pa good
  refine ⟨C,pc,?_⟩
  intro n m hn hm x t a
  refine ⟨g n m hn hm,?_⟩
  have p := g m n hm hn
  rw [Above,target,show time m n = t by unfold t time; ring,
    show (m:ℝ)-n = -x by unfold x; ring,fee,neg_sq,
    show -x+C*(K k*(1+log t)+x^2/t) = -(x-a) by unfold a fee; ring,
    U,neg_div] at p
  unfold U
  linarith only [p,Bell.flip h ((x-a)/√t),Contest.flip k hn hm]

theorem full (k : ℕ) :
    ∃ σ : ℝ, ∃ h : 1 ≤ σ, σ ≤ D k ∧ RatValue σ ∧ (∃ δ, Stable k σ δ) ∧
      ∃ C : ℝ, 1 ≤ C ∧ Law k h C := by
  obtain ⟨σ,h,hi,rat,g,_,_,A,p,b⟩ := normal_rate k
  exact ⟨σ,h,hi,rat,g,law b p g⟩

#print axioms full
end
end DoubleSix.Heat.Warp
