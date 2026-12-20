import DoubleSix.Periodic
import DoubleSix.Mass

/-! An unconditional limit law. A stationary policy is not required.
All positive score sequences satisfying the sparse opening law have
an asymptotic scale pattern with period one of the five award sizes. -/
namespace DoubleSix.Series
open Orbit Filter Function Topology Set

def Sparse (H : Opening) : Prop :=
  ∀ {v w}, (∀ j, Award j → j ≠ 5 → v j ≤ w j) → H v ≤ H w

def index (j : ℕ) : Fin 6 := ⟨(j-1)%6,Nat.mod_lt _ (by decide)⟩

noncomputable def update (H : Opening) (t : ℝ) (v : V) : V :=
  fun i => if i = 0 then weighted H t (fun j => v (index j)) else v (back i)
noncomputable def recent (P : Reward) (t : ℝ) (n : ℕ) : V :=
  fun i => normalized P t (n+5-i.val)

variable {H : Opening} {P : Reward} {t : ℝ} (s : Sequence H P) (root : Root H t)

theorem index_val {j} (h : Award j) : (index j).val = j-1 :=
  Nat.mod_eq_of_lt (by unfold Award at h; omega)

include s root

theorem next_recent (n : ℕ) : update H t (recent P t n) = recent P t (n+1) := by
  funext i
  rw [update]
  split
  · subst i
    change weighted H t (fun j => recent P t n (index j)) = normalized P t (n+6)
    rw [s.rescale root,weighted,weighted]
    have e (j) (hj : Award j) :
        recent P t n (index j) = window (normalized P t) (n+6) j := by
      rw [recent,index_val hj,window]
      unfold Award at hj
      congr 1
      omega
    exact le_antisymm (s.mono fun j hj => (congrArg (t^j * ·) (e j hj)).le)
      (s.mono fun j hj => (congrArg (t^j * ·) (e j hj)).ge)
  simp only [recent,back]
  congr 1
  omega

theorem contained (n) (i) :
    1/t^5 ≤ recent P t n i ∧ recent P t n i ≤ 1 := by
  unfold recent
  have q := s.geometric root (n+5-i.val)
  refine ⟨?_,q.1⟩
  rw [normalized,div_le_iff₀ (pow_pos (zero_lt_one.trans_le root.1) _),
    mul_right_comm,← pow_add]
  exact q.2

theorem bound_update {x : V} (h : ∀ i, 1/t^5 ≤ x i ∧ x i ≤ 1) (i) :
    1/t^5 ≤ update H t x i ∧ update H t x i ≤ 1 := by
  have p := zero_lt_one.trans_le root.1
  have a : H (fun j => t^j) = 1 := root.2
  have f := s.scale (div_nonneg zero_le_one (pow_nonneg p.le 5)) (fun j => t^j)
  rw [a,mul_one] at f
  rw [update]
  split
  · unfold weighted
    constructor
    · rw [← f]
      apply s.mono
      intro j _
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (h _).1 (pow_nonneg p.le _)
    rw [← a]
    exact s.mono fun j _ => mul_le_of_le_one_right (pow_nonneg p.le _) (h _).2
  exact h _

theorem compare_update {x y : V} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i, x i ≤ c * y i) (i) : update H t x i ≤ c * update H t y i := by
  simp only [update]
  split
  · unfold weighted
    rw [← s.scale hc]
    apply s.mono
    intro j _
    rw [mul_left_comm c]
    exact mul_le_mul_of_nonneg_left (h _) (pow_nonneg (zero_le_one.trans root.1) _)
  exact h _

def box (t : ℝ) : Set V := {x | ∀ i, x i ∈ Icc (1/t^5) 1}

omit s in
theorem inside {x : V} (h : x ∈ box t) : Pos x :=
  fun i => lt_of_lt_of_le (div_pos zero_lt_one (pow_pos (zero_lt_one.trans_le root.1) _)) (h i).1

noncomputable def system (s : Sequence H P) (root : Root H t) : Motion where
  f := update H t
  box := box t
  compact := isCompact_pi_infinite fun _ => isCompact_Icc
  inside := inside root
  stay h := bound_update s root h
  move hx hy := best (inside root (bound_update s root hy))
    (compare_update s root (positive (inside root hx) (inside root hy)).le (bound _ (inside root hy)))
  start := recent P t 0
  init := contained s root 0

theorem path_recent (n) : (system s root).path n = recent P t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Motion.path_shift,ih]
    exact next_recent s root n

theorem delays (sp : Sparse H) : Delayed (system s root) := by
  constructor
  · intro v i a
    exact if_neg a
  · intro x y _ _ c hc h
    change weighted H t (fun j => x (index j)) ≤ c * weighted H t (fun j => y (index j))
    rw [weighted,weighted,← s.scale hc]
    apply sp
    intro j hj e
    rw [mul_left_comm c]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (zero_le_one.trans root.1) j)
    apply h
    intro p
    have q := index_val hj
    rw [p] at q
    unfold Award at hj
    omega

theorem phases (sp : Sparse H) :
    ∃ d ∈ BitCycle.delays, ∃ c : ℕ → ℝ, ∀ i, 1/t^5 ≤ c i ∧ c i ≤ 1 ∧ c (i+d) = c i ∧
      Tendsto (fun n => t^(d*n+i) * P (d*n+i)) atTop (𝓝 (c i)) := by
  obtain ⟨d,hd,z,hz,e,h⟩ := (delays s root sp).convergence
  refine ⟨d,hd,fun i => ((system s root).f^[i] z) 5,fun i => ?_⟩
  have q : (system s root).f^[i] z ∈ box t :=
    (system s root).subset ((system s root).invariant hz i)
  refine ⟨(q 5).1,(q 5).2,?_,?_⟩
  · dsimp only; rw [iterate_add_apply,e]
  have r := tendsto_pi_nhds.mp (h i) 5
  simpa only [path_recent,recent,normalized,show (5:Fin 6).val=5 by rfl,
    Nat.add_sub_cancel] using r

#print axioms phases
end DoubleSix.Series
