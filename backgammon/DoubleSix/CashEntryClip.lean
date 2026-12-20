import DoubleSix.CashPhases

/-! The safe-only testing result for phases within a turn. -/
namespace DoubleSix.Cash.Entry
open Filter Topology
noncomputable section
variable {S C D : Type} {G : Game S} {i : Bool} {σ : Actor S C} {τ : Actor S D}
variable {t : Tree S} {c : C} {d : D}

theorem truncated (ok : Rules G) (τ : Actor S D) (d : D) (n : ℕ) :
    Safe G i (clip τ) t (n+1,d) := by
  intro Y u e
  exact ⟨cash (fun _ : S => Cash.ceiling n) t,fun m =>
    clip_move τ u (i:=i) (K:=Cash.gross G i (clip τ) u m) n
      (clip_bound τ u ok i m n) t d e⟩

theorem estimate (ok : Rules G) (safe : Safe G i σ t c) (τ : Actor S D)
    (d : D) (n : ℕ) :
    expected G i σ (clip τ) t c (n+1,d) ≤
      net G i σ τ n t c d + 3 * capital G i σ τ n t c d := by
  have h := (safe (clip τ) (n+1,d)).net_limit.comp (tendsto_add_atTop_nat n)
  apply le_of_tendsto h
  apply Eventually.of_forall
  intro m
  change net G i σ (clip τ) (m+n) t c (n+1,d) ≤ _
  let K := fun s y z => Cash.net G i σ (clip τ) m s y (0,z)
  have a : K ≤ (3:ℝ) • (1 : Price S C D) := by
    intro s y z
    change _ ≤ 3*1
    rw [mul_one]
    exact clip_zero_tail σ τ ok i m s y z
  have eq : ∀ s y z, Cash.net G i σ (clip τ) (n+m) s y (n,z) =
      run G i σ τ 2 (signed i) K n s y z := by
    intro s y z
    unfold K Cash.net paid
    rw [run_comp,copy_until]
  rw [Nat.add_comm,← cut_value]
  change one i σ (clip τ) 2 (signed i) (Cash.net G i σ (clip τ) (n+m)) t c (n+1,d) ≤ _
  rw [copy_one eq t c d]
  exact one_mono _ _ _ (by norm_num) le_rfl (run_mono _ _ _ _ (by norm_num) le_rfl a n) t c d

theorem protected_iff (ok : Rules G) {r : ℝ} :
    Security G i σ t c r ↔ Safe G i σ t c ∧
      ∀ {Y : Type} (η : Actor S Y) (e : Y), Safe G (!i) η t e →
        r ≤ expected G i σ η t c e := by
  constructor
  · rintro ⟨h,q⟩
    exact ⟨h,fun u b _ => q u b⟩
  rintro ⟨h,q⟩
  refine ⟨h,?_⟩
  intro E u b
  have p := h u b
  have lim := p.net_limit.add ((p.vanish ok).const_mul 3)
  rw [mul_zero,add_zero] at lim
  apply ge_of_tendsto lim
  exact Eventually.of_forall fun n =>
    (q _ _ (truncated ok u b n)).trans (estimate ok h u b n)

#print axioms protected_iff
end
end DoubleSix.Cash.Entry
