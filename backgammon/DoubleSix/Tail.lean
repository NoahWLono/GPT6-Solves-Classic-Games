import DoubleSix.Faster
import DoubleSix.Stochastic
import DoubleSix.Security

/-!
Survival probabilities for arbitrary finite, history-dependent decision trees.
Roll choices specify a contingent move for every ordered pair. Mixtures can
mix entire contingent plans and can differ at repeated visits to a board.
The optional zero constructor also allows early termination by a pass.
-/
namespace DoubleSix.Rules
open DoubleSix.Bear (rolls mass sum_mono)
open Filter Topology
abbrev Roll := Nat × Nat

inductive Survival : Nat → Board → ℝ → Prop
| out (n b) : Survival n b 0
| cutoff {b} (live : ¬finished b) : Survival 0 b 1
| turn {n b} (live : ¬finished b) (f : Roll → ℝ) (action : Roll → Result)
    (ok : ∀ r ∈ rolls, action r ∈ moves b r.1 r.2)
    (sub : ∀ r ∈ rolls, Survival n (action r).2.swap (f r)) :
    Survival (n+1) b ((rolls.map f).sum / 36)
| mix {n b x y} (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (l : Survival n b x) (r : Survival n b y) :
    Survival n b (t*x+(1-t)*y)

theorem mix_le {t x y m : ℝ} (ht : 0 ≤ t) (hu : t ≤ 1) (hx : x ≤ m) (hy : y ≤ m) :
    t*x+(1-t)*y ≤ m := by
  linarith [mul_le_mul_of_nonneg_left hx ht,mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hu)]

theorem constant_sum (l : List Roll) (m : ℝ) : (l.map fun _ => m).sum = l.length*m := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,ih,List.length_cons]; push_cast; ring

theorem bounded_sum (f : Roll → ℝ) (l : List Roll) (m : ℝ)
    (ub : ∀ r ∈ l, f r ≤ m) : (l.map f).sum ≤ l.length*m := by
  rw [← constant_sum]
  exact sum_mono l f _ ub

theorem gap_sum (f : Roll → ℝ) (l : List Roll) (m : ℝ) (i : Roll)
    (ub : ∀ r ∈ l, f r ≤ m) (mem : i ∈ l) :
    (l.map f).sum ≤ l.length*m - m + f i := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have aux := fun r hr => ub r (List.mem_cons_of_mem a hr)
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    push_cast
    rcases List.mem_cons.mp mem with rfl|h
    · linarith [bounded_sum f l m aux]
    · linarith [ih aux h,ub a List.mem_cons_self]

theorem survival_unit {n b x} (s : Survival n b x) : 0 ≤ x ∧ x ≤ 1 := by
  induction s with
  | out => simp
  | cutoff => simp
  | turn _ f action _ _ ih =>
    have x := sum_mono rolls (fun _ => 0) f (fun r hr => (ih r hr).1)
    rw [constant_sum,mul_zero] at x
    have y := bounded_sum f rolls 1 (fun r hr => (ih r hr).2)
    rw [mass.1] at y
    constructor <;> push_cast at y <;> linarith
  | mix t ht hu _ _ ih jh =>
    exact ⟨add_nonneg (mul_nonneg ht ih.1) (mul_nonneg (sub_nonneg.mpr hu) jh.1),
      mix_le ht hu ih.2 jh.2⟩

def UB (n : Nat) (m : ℝ) : Prop :=
  ∀ b x, Valid 15 b → unlocked b → Survival n b x → x ≤ m

theorem ub_later {n : Nat} {m : ℝ} (hm : 0 ≤ m) (h : UB n m)
    {k b x} (s : Survival k b x) (hk : n ≤ k) (v : Valid 15 b) (u : unlocked b) : x ≤ m := by
  induction s with
  | out => exact hm
  | @cutoff b live =>
    have : n=0 := by omega
    subst n; exact h _ _ v u (.cutoff live)
  | @turn k b live f a ok sub ih =>
    by_cases eq : n=k+1
    · subst n; exact h _ _ v u (.turn live f a ok sub)
    have aux := bounded_sum f rolls m (fun r hr => ih r hr (by omega)
      (valid_swap (turn_valid v (ok r hr))) (turn_unlocked (ok r hr) u))
    rw [mass.1] at aux
    push_cast at aux
    linarith
  | mix _ ht hu _ _ ih jh => exact mix_le ht hu (ih hk v u) (jh hk v u)

theorem forced_bound {n : Nat} {m : ℝ} (hm : 0 ≤ m) (h : UB n m)
    {k b x} (s : Survival k b x) (v : Valid 15 b) (u : unlocked b)
    (j : Nat) (time : k=n+j) (force : Forces j b) :
    x ≤ (1-((1:ℝ)/36)^j)*m := by
  induction s generalizing j with
  | out =>
    have w : ((1:ℝ)/36)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_nonneg (sub_nonneg.mpr w) hm
  | cutoff live =>
    have : j=0 := by omega
    subst j
    cases force with
    | done stop => contradiction
  | @turn k b live f a ok sub ih =>
    cases force with
    | done stop => contradiction
    | @step i _ d hd all =>
      have ht : k=n+i := by omega
      have mem : (d,d) ∈ rolls := by
        have aux : ∀ t ∈ [1,2,3,4,5,6], (t,t) ∈ rolls := by decide +kernel
        apply aux; simp; omega
      have q := ok (d,d) mem
      have drop := ih (d,d) mem (valid_swap (turn_valid v q)) (turn_unlocked q u)
        i ht (all _ q)
      have total := gap_sum f rolls m (d,d) (fun r hr =>
        ub_later hm h (sub r hr) (by omega) (valid_swap (turn_valid v (ok r hr)))
          (turn_unlocked (ok r hr) u)) mem
      rw [mass.1] at total
      push_cast at total
      rw [pow_succ]
      linarith
  | mix _ ht hu _ _ ih jh =>
    exact mix_le ht hu (ih v u j time force) (jh v u j time force)

noncomputable def rho : ℝ := 1-((1:ℝ)/36)^1260

theorem rho_range : 0 ≤ rho ∧ rho < 1 := by
  unfold rho
  exact ⟨sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)),
    sub_lt_self _ (pow_pos (by norm_num) _)⟩

theorem uniform_tail (k : Nat) : UB (1260*k) (rho^k) := by
  induction k with
  | zero => intro b x v u h; rw [pow_zero]; exact (survival_unit h).2
  | succ k ih =>
    intro b x v u s
    rw [pow_succ']
    exact forced_bound (pow_nonneg rho_range.1 _) ih s v u 1260
      (Nat.mul_succ 1260 k) (Burden.rapid v (by decide) u)

/-- Survival along the block horizons tends to zero, uniformly even if the
choice of strategy tree varies with k. -/
theorem almost_sure {b : Board} (v : Valid 15 b) (u : unlocked b) (p : ℕ → ℝ)
    (h : ∀ k, Survival (1260*k) b (p k)) : Tendsto p atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one rho_range.1 rho_range.2)
    (fun k => (survival_unit (h k)).1) (fun k => uniform_tail k _ _ v u (h k))

#print axioms uniform_tail
#print axioms almost_sure
end DoubleSix.Rules
