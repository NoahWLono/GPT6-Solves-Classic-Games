import DoubleSix.CashHorizon

/-! A geometric bound for the outstanding absolute award, uniformly
over unrestricted, possibly randomized opposing strategies. -/
namespace DoubleSix.Cash.Witness
open Filter Topology
noncomputable section
variable {S D : Type} {G : Game S} {i : Bool} {a : S → ℝ}
variable (w : Witness G i a) (f : Funds G) (τ : Actor S D)
variable (ok : Rules G) (lo : initial ≤ w.v) (hi : ∀ s, a s ≤ 3)

include ok lo hi in
theorem future (n : ℕ) (s : S) (c : Mode) (d : D) (h : w.possible c) :
    run G i w.actor τ 2 0 (w.cap f) n s c d ≤ w.ratio f ^ n * w.cap f s c d := by
  induction n generalizing s c d with
  | zero => simp [run]
  | succ n ih =>
    rw [run]
    have ord : ∀ s c d, w.possible c →
        run G i w.actor τ 2 0 (w.cap f) n s c d ≤
        ((w.ratio f ^ n) • w.cap f) s c d := ih
    apply (w.restricted τ ord (G s) c d h).trans
    have eq := one_scale i w.actor τ 2 (w.ratio f ^ n) 0 (w.cap f) (G s) c d
    rw [smul_zero] at eq
    rw [eq,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (w.immediate f τ ok lo hi s c d h)
      (pow_nonneg (w.range f).1 _)

include ok lo hi in
theorem stake (n : ℕ) (s : S) (c : Mode) (d : D) (h : w.possible c) :
    capital G i w.actor τ n s c d ≤ w.ratio f ^ n * w.cap f s c d :=
  (run_mono G i w.actor τ (by norm_num) le_rfl (w.min_charge f τ ok) n s c d).trans
    (w.future f τ ok lo hi n s c d h)

include ok in
theorem covered {p : ℝ → ℝ} (hp : p ≤ abs) (m : ℕ) :
    paid G i w.actor τ p m ≤ w.cap f := by
  have first : run G i w.actor τ 2 abs (w.cap f) 1 ≤ w.cap f :=
    fun s c d => (le_add_of_nonneg_left zero_le_one).trans (w.drift f τ ok s c d)
  exact (run_mono G i w.actor τ (by norm_num) hp (w.cap_pos f) m).trans
    (run_upper _ _ _ _ (by norm_num) first m)

include ok lo hi in
theorem later {p : ℝ → ℝ} (hp : p ≤ abs) (n m : ℕ)
    (s : S) (c : Mode) (d : D) (h : w.possible c) :
    paid G i w.actor τ p (n+m) s c d - paid G i w.actor τ p n s c d ≤
      w.ratio f ^ n * w.cap f s c d := by
  unfold paid
  rw [run_comp,split]
  simp only [Pi.add_apply,add_sub_cancel_left]
  exact (run_mono _ _ _ _ (by norm_num) le_rfl (w.covered f τ ok hp m) n s c d).trans
    (w.future f τ ok lo hi n s c d h)

include ok lo hi in
theorem error (n : ℕ) (s : S) (c : Mode) (d : D) (h : w.possible c) :
    |expected G i w.actor τ s c d - net G i w.actor τ n s c d| ≤
      w.ratio f ^ n * w.cap f s c d := by
  have int : Integrable G i w.actor τ s c d :=
    ⟨w.cap f s c d,fun m => w.covered f τ ok le_rfl m s c d⟩
  apply le_of_tendsto ((int.net_limit.sub_const (net G i w.actor τ n s c d)).abs)
  filter_upwards [eventually_ge_atTop n] with z hz
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hz
  have pos : signed i ≤ abs := fun x => (le_abs_self _).trans_eq (abs_signed i x)
  have neg : (-1:ℝ) • signed i ≤ abs := by
    intro x
    simp only [Pi.smul_apply,smul_eq_mul,neg_one_mul]
    exact (neg_le_abs _).trans_eq (abs_signed i x)
  refine abs_le.mpr ⟨?_,w.later f τ ok lo hi pos n m s c d h⟩
  have t := w.later f τ ok lo hi neg n m s c d h
  have sc (k : ℕ) := run_scale G i w.actor τ 2 (-1) (signed i) 0 k
  simp only [smul_zero] at sc
  simp only [paid,sc,Pi.smul_apply,smul_eq_mul,neg_one_mul] at t
  unfold net paid
  linarith only [t]

#print axioms stake
#print axioms error
end
end DoubleSix.Cash.Witness
