import DoubleSix.CashActor
import DoubleSix.CashRisk

/-! Pricing stopped histories, including the capital left at cutoff.
The two actors can carry independent, unbounded memory. -/
namespace DoubleSix.Cash
open Filter Topology
noncomputable section
variable {S C D : Type} (G : Game S) (i : Bool) (σ : Actor S C) (τ : Actor S D)

def run (q : ℝ) (f : ℝ → ℝ) (K : Price S C D) : ℕ → Price S C D
| 0 => K
| n+1 => fun s => one i σ τ q f (run q f K n) (G s)

def paid (f : ℝ → ℝ) (n : ℕ) := run G i σ τ 2 f 0 n
def gross := paid G i σ τ abs
def net := paid G i σ τ (signed i)
def alive (q : ℝ) (n : ℕ) := run G i σ τ q 0 1 n
def capital := alive G i σ τ 2
def mass := alive G i σ τ 1

variable {q : ℝ} {f g : ℝ → ℝ} {K L : Price S C D}

theorem run_mono (pq : 0 ≤ q) (fg : f ≤ g) (h : K ≤ L) (n : ℕ) :
    run G i σ τ q f K n ≤ run G i σ τ q g L n := by
  induction n with
  | zero => exact h
  | succ n ih => exact fun s c d => one_mono i σ τ pq fg ih (G s) c d

@[simp] theorem run_zero (q : ℝ) (n : ℕ) : run G i σ τ q 0 0 n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => funext s c d;rw [run,ih];exact one_zero i σ τ q _ c d

theorem run_pos (pq : 0 ≤ q) (pf : 0 ≤ f) (pK : 0 ≤ K) (n : ℕ) :
    0 ≤ run G i σ τ q f K n :=
  (run_zero G i σ τ q n).ge.trans (run_mono G i σ τ pq pf pK n)

theorem run_add (q : ℝ) (f g : ℝ → ℝ) (K L : Price S C D) (n : ℕ) :
    run G i σ τ q (f+g) (K+L) n = run G i σ τ q f K n + run G i σ τ q g L n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s c d
    simp only [run,ih,one_add,Pi.add_apply]

theorem run_scale (q z : ℝ) (f : ℝ → ℝ) (K : Price S C D) (n : ℕ) :
    run G i σ τ q (z • f) (z • K) n = z • run G i σ τ q f K n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s c d
    simp only [run,ih,one_scale,Pi.smul_apply,smul_eq_mul]

theorem split (q : ℝ) (f : ℝ → ℝ) (K : Price S C D) (n : ℕ) :
    run G i σ τ q f K n = run G i σ τ q f 0 n + run G i σ τ q 0 K n := by
  simpa only [add_zero,zero_add] using
    run_add G i σ τ q f 0 0 K n

theorem run_comp (q : ℝ) (f : ℝ → ℝ) (K : Price S C D) (n m : ℕ) :
    run G i σ τ q f K (n+m) = run G i σ τ q f (run G i σ τ q f K m) n := by
  induction n with
  | zero => simp [run]
  | succ n ih => rw [Nat.succ_add,run,ih,run]

theorem run_flip (q : ℝ) (f : ℝ → ℝ) (K : Price S C D) (n : ℕ) :
    run G (!i) τ σ q f (rev K) n = rev (run G i σ τ q f K n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s d c
    rw [run,ih]
    exact one_flip i σ τ q f _ _ c d

theorem gross_flip (n : ℕ) (s : S) (c : C) (d : D) :
    gross G (!i) τ σ n s d c = gross G i σ τ n s c d := by
  exact congrFun (congrFun (congrFun (run_flip G i σ τ 2 abs 0 n) s) d) c

theorem net_flip (n : ℕ) (s : S) (c : C) (d : D) :
    net G (!i) τ σ n s d c = -net G i σ τ n s c d := by
  have neg : signed (!i) = (-1:ℝ) • signed i := by funext r; simp [flip]
  unfold net paid
  rw [neg,← show rev (0 : Price S C D) = 0 from rfl,run_flip]
  have h := run_scale G i σ τ 2 (-1) (signed i) 0 n
  simp only [smul_zero] at h
  rw [h]
  simp [rev]

theorem run_lower (pq : 0 ≤ q) (h : K ≤ run G i σ τ q f K 1) (n : ℕ) :
    K ≤ run G i σ τ q f K n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Nat.add_comm,run_comp]
    exact h.trans (run_mono G i σ τ pq le_rfl ih 1)

theorem run_upper (pq : 0 ≤ q) (h : run G i σ τ q f K 1 ≤ K) (n : ℕ) :
    run G i σ τ q f K n ≤ K := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [Nat.add_comm,run_comp]
    exact (run_mono G i σ τ pq le_rfl ih 1).trans h

theorem paid_inc (pf : 0 ≤ f) : Monotone (paid G i σ τ f) := by
  intro m n le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold paid
  rw [run_comp]
  exact run_mono G i σ τ (by norm_num) le_rfl
    (run_pos G i σ τ (by norm_num) pf le_rfl _) _

theorem residual (n : ℕ) {B : ℝ} (h : K ≤ B • (1 : Price S C D)) :
    run G i σ τ 2 0 K n ≤ B • capital G i σ τ n := by
  have w := run_scale G i σ τ 2 B 0 1 n
  rw [smul_zero] at w
  exact (run_mono G i σ τ (by norm_num) le_rfl h n).trans w.le

end
end DoubleSix.Cash
