import DoubleSix.CashTail

/-! Expectations are used under an Integrable hypothesis only.
A pair of one-step inequalities certifies a lower guarantee and
absolute integrability against every opponent, memory included. -/
namespace DoubleSix.Cash
open Filter Topology
noncomputable section
variable {S C D : Type} {G : Game S} {i : Bool} {σ : Actor S C} {τ : Actor S D}
variable {s : S} {c : C} {d : D}

def expected (G : Game S) (i : Bool) (σ : Actor S C) (τ : Actor S D)
    (s : S) (c : C) (d : D) := limUnder atTop (fun n => net G i σ τ n s c d)

theorem Integrable.net_limit (h : Integrable G i σ τ s c d) :
    Tendsto (fun n => net G i σ τ n s c d) atTop (𝓝 (expected G i σ τ s c d)) := by
  have a : (0 : ℝ → ℝ) ≤ abs + signed i := by
    intro x
    have p := neg_le_abs (signed i x)
    rw [abs_signed] at p
    exact neg_le_iff_add_nonneg.mp p
  have b : abs + signed i ≤ (2:ℝ) • (abs : ℝ → ℝ) := by
    intro x
    have p := le_abs_self (signed i x)
    rw [abs_signed] at p
    change |x| + signed i x ≤ 2 * |x|
    linarith only [p]
  obtain ⟨B,v⟩ := h.gross_limit
  obtain ⟨M,u⟩ := h
  let f := fun n => paid G i σ τ (abs + signed i) n s c d
  have m : Monotone f := fun _ _ le => paid_inc G i σ τ a le s c d
  have high (n : ℕ) : f n ≤ 2*M := by
    have z := run_mono G i σ τ (K:=0) (L:=0) (by norm_num : (0:ℝ) ≤ 2) b le_rfl n s c d
    have eq := run_scale G i σ τ 2 2 abs 0 n
    rw [smul_zero] at eq
    rw [eq] at z
    exact z.trans (mul_le_mul_of_nonneg_left (u n) (by norm_num))
  have w := (tendsto_atTop_ciSup m ⟨2*M,by rintro _ ⟨k,rfl⟩; exact high k⟩).sub v
  have lim : Tendsto (fun n => net G i σ τ n s c d) atTop (𝓝 ((⨆ n, f n)-B)) := by
    apply w.congr
    intro n
    unfold f net gross paid
    have eq := run_add G i σ τ 2 abs (signed i) 0 0 n
    rw [zero_add] at eq
    simp only [eq,Pi.add_apply,add_sub_cancel_left]
  unfold expected
  rw [lim.limUnder_eq]
  exact lim

theorem Integrable.opposite (h : Integrable G i σ τ s c d) :
    expected G (!i) τ σ s d c = -expected G i σ τ s c d := by
  refine tendsto_nhds_unique h.flip.net_limit ?_
  exact h.net_limit.neg.congr fun n => (net_flip _ _ _ _ n s c d).symm

theorem Integrable.guarantee (h : Integrable G i σ τ s c d) (ok : Rules G)
    {L : Price S C D} (gain : L ≤ run G i σ τ 2 (signed i) L 1)
    (B : ℝ) (hi : L ≤ B • (1 : Price S C D)) :
    L s c d ≤ expected G i σ τ s c d := by
  have v := h.net_limit.add ((h.vanish ok).const_mul B)
  rw [mul_zero,add_zero] at v
  apply ge_of_tendsto v
  apply Eventually.of_forall
  intro n
  have a := run_lower G i σ τ (by norm_num) gain n s c d
  rw [split] at a
  exact a.trans (add_le_add (le_refl (net G i σ τ n s c d)) (residual G i σ τ n hi s c d))

theorem Integrable.ceiling (h : Integrable G i σ τ s c d) (ok : Rules G)
    {L : Price S C D} (loss : run G i σ τ 2 (signed i) L 1 ≤ L)
    (B : ℝ) (lo : B • (1 : Price S C D) ≤ L) :
    expected G i σ τ s c d ≤ L s c d := by
  have v := h.net_limit.add ((h.vanish ok).const_mul B)
  rw [mul_zero,add_zero] at v
  apply le_of_tendsto v
  apply Eventually.of_forall
  intro n
  have a := run_upper G i σ τ (by norm_num) loss n s c d
  rw [split] at a
  have w := run_scale G i σ τ 2 B 0 1 n
  rw [smul_zero] at w
  have l := w.ge.trans (run_mono G i σ τ (by norm_num) le_rfl lo n)
  exact (add_le_add (le_refl (net G i σ τ n s c d)) (l s c d)).trans a

theorem integrable_of_charge {H : Price S C D} (pos : 0 ≤ H)
    (cost : run G i σ τ 2 abs H 1 ≤ H) (s : S) (c : C) (d : D) :
    Integrable G i σ τ s c d := by
  refine ⟨H s c d,fun n => ?_⟩
  exact ((run_mono G i σ τ (by norm_num : (0:ℝ) ≤ 2) le_rfl pos n).trans
    (run_upper G i σ τ (by norm_num) cost n)) s c d

def Safe (G : Game S) (i : Bool) (σ : Actor S C) (s : S) (c : C) : Prop :=
  ∀ {D : Type} (τ : Actor S D) (d : D), Integrable G i σ τ s c d

def Security (G : Game S) (i : Bool) (σ : Actor S C) (s : S) (c : C) (r : ℝ) : Prop :=
  Safe G i σ s c ∧ ∀ {D : Type} (τ : Actor S D) (d : D), r ≤ expected G i σ τ s c d

#print axioms Integrable.guarantee
#print axioms integrable_of_charge
end
end DoubleSix.Cash
