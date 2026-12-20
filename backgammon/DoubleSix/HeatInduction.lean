import DoubleSix.HeatBound
import DoubleSix.HeatReserve
import DoubleSix.GaussTail

/-! From a one-game inequality to all scores. A fixed horizontal
shift allows comparison even on the first time slice. Symmetry at
the end gives the second half of the estimate. -/
namespace DoubleSix.Heat
open DoubleSix.Contest DoubleSix.Cell Real Filter Topology
noncomputable section

variable {σ C a ε : ℝ} {k N n m : ℕ}

def time (n m : ℕ) := (n:ℝ)+m
def U (h : 1 ≤ σ) (x t : ℝ) := Bell.tail h (x/√t)
def bundle (h : 1 ≤ σ) (x t : ℝ) : Prize :=
  fun p j => U h (x-z p j) (t-j)
def shifted (h : 1 ≤ σ) (a : ℝ) (n m : ℕ) := U h ((n:ℝ)-m+a) (time n m)

def Local (k : ℕ) (h : 1 ≤ σ) (C : ℝ) (N : ℕ) : Prop :=
  ∀ x t : ℝ, N ≤ t → U h x t ≤ H k (bundle h x t) + defect C t

def Lower (k : ℕ) (h : 1 ≤ σ) (a C ε : ℝ) (n m : ℕ) :=
  shifted h a n m + reserve C (time n m) ≤ F k n m + 2*ε

theorem cast_time : (N:ℝ) ≤ time n m ↔ N ≤ n+m := by
  unfold time
  exact_mod_cast Iff.rfl

variable {h : 1 ≤ σ}

theorem step_time (hn : D k < n) (hm : D k < m) (j : ℕ) (hj : 0 < j)
    (dj : j ≤ D k) :
    time (n-j) m = time n m - j ∧ time n (m-j) = time n m - j ∧
    0 < time n m - j ∧ time n m - j + 1 ≤ time n m := by
  have e : (j:ℝ) < n := by exact_mod_cast dj.trans_lt hn
  have p : (1:ℝ) ≤ j := by exact_mod_cast hj
  unfold time
  rw [Nat.cast_sub (by omega : j ≤ n),Nat.cast_sub (by omega : j ≤ m)]
  exact ⟨by ring,by ring,by linarith only [e,Nat.cast_nonneg (α:=ℝ) m],by linarith⟩

theorem advance (law : Local k h C N) (p : 0 ≤ C)
    (hn : D k < n) (hm : D k < m) (nt : N ≤ n+m)
    (win : ∀ j, 0 < j → j ≤ D k → Lower k h a C ε (n-j) m)
    (lose : ∀ j, 0 < j → j ≤ D k → Lower k h a C ε n (m-j)) :
    Lower k h a C ε n m := by
  let t := time n m
  let x := (n:ℝ)-m+a
  have fit : H k (bundle h x t) ≤ H k (child k n m) +
      (2*ε - reserve C t - defect C t) := by
    apply near
    intro b j hj dj
    obtain ⟨w,l,s,g⟩ := step_time hn hm j hj dj
    have r := pays p s g
    cases b
    · have e := win j hj dj
      unfold Lower shifted at e
      rw [w,Nat.cast_sub (by omega : j ≤ n),show (n:ℝ)-j-m+a = x-j by unfold x; ring] at e
      change U h (x-j) (time n m-j) ≤ F k (n-j) m + _
      unfold t
      linarith only [e,r]
    have e := lose j hj dj
    unfold Lower shifted at e
    rw [l,Nat.cast_sub (by omega : j ≤ m),show (n:ℝ)-((m:ℝ)-j)+a = x- -(j:ℝ) by unfold x; ring] at e
    change U h (x- -(j:ℝ)) (time n m-j) ≤ F k n (m-j) + _
    unfold t
    linarith only [e,r]
  rw [← dynamic k hn hm] at fit
  change U h x t + reserve C t ≤ _
  linarith only [fit,law x t (cast_time.mpr nt)]

theorem induction (law : Local k h C N) (p : 0 ≤ C)
    (side : ∀ n m, 0 < n → 0 < m → N ≤ n+m →
      (n ≤ D k ∨ m ≤ N + D k) → Lower k h a C ε n m)
    (hn : 0 < n) (hm : 0 < m) (nt : N ≤ n+m) :
    Lower k h a C ε n m := by
  suffices aux : ∀ s n m, n+m < s → 0 < n → 0 < m → N ≤ n+m →
      Lower k h a C ε n m from aux _ _ _ (Nat.lt_succ_self _) hn hm nt
  intro s
  induction s with
  | zero => intros; omega
  | succ s ih =>
    intro i j lt hi hj zt
    by_cases b : i ≤ D k ∨ j ≤ N + D k
    · exact side i j hi hj zt b
    refine advance law p (by omega) (by omega) zt ?_ ?_
    · exact fun l pl dl => ih _ _ (by omega) (by omega) hj (by omega)
    exact fun l pl dl => ih _ _ (by omega) hi (by omega) (by omega)

#print axioms induction
end
end DoubleSix.Heat
