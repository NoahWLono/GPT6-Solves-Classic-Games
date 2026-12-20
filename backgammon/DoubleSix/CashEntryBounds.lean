import DoubleSix.CashEntry

/-! An arbitrary first finite tree followed by regular turns. -/
namespace DoubleSix.Cash.Entry
open Filter Topology
noncomputable section
variable {S C D : Type} {G : Game S} {i : Bool} {σ : Actor S C} {τ : Actor S D}
variable {t : Tree S} {c : C} {d : D} {L : Price S C D}

theorem cut_value (G : Game S) (i : Bool) (σ : Actor S C) (τ : Actor S D)
    (B : ℝ) (n : ℕ) (t : Tree S) (c : C) (d : D) :
    one i σ τ 2 (signed i) (run G i σ τ 2 (signed i) (B • 1) n) t c d =
      net G i σ τ n t c d + B*capital G i σ τ n t c d := by
  have k := run_scale G i σ τ 2 B 0 1 n
  rw [smul_zero] at k
  have z := one_add i σ τ 2 (signed i) 0 (Cash.net G i σ τ n) (B • Cash.capital G i σ τ n) t c d
  rw [add_zero] at z
  have p := one_scale i σ τ 2 B 0 (Cash.capital G i σ τ n) t c d
  rw [smul_zero] at p
  rw [p] at z
  rw [split,k]
  exact z

theorem Integrable.guarantee (int : Integrable G i σ τ t c d) (ok : Rules G)
    (gain : L ≤ run G i σ τ 2 (signed i) L 1) {B : ℝ} (hi : L ≤ B • (1 : Price S C D)) :
    one i σ τ 2 (signed i) L t c d ≤ expected G i σ τ t c d := by
  have v := int.net_limit.add ((int.vanish ok).const_mul B)
  rw [mul_zero,add_zero] at v
  apply ge_of_tendsto v
  apply Eventually.of_forall
  intro n
  have r := (run_lower G i σ τ (by norm_num) gain n).trans
    (run_mono G i σ τ (by norm_num) le_rfl hi n)
  exact (one_mono _ _ _ (by norm_num) le_rfl r t c d).trans
    (cut_value G i σ τ B n t c d).le

theorem Integrable.ceiling (int : Integrable G i σ τ t c d) (ok : Rules G)
    (loss : run G i σ τ 2 (signed i) L 1 ≤ L) {B : ℝ} (lo : B • (1 : Price S C D) ≤ L) :
    expected G i σ τ t c d ≤ one i σ τ 2 (signed i) L t c d := by
  have v := int.net_limit.add ((int.vanish ok).const_mul B)
  rw [mul_zero,add_zero] at v
  apply le_of_tendsto v
  apply Eventually.of_forall
  intro n
  have r := (run_mono G i σ τ (by norm_num) le_rfl lo n).trans
    (run_upper G i σ τ (by norm_num) loss n)
  exact (cut_value G i σ τ B n t c d).ge.trans (one_mono _ _ _ (by norm_num) le_rfl r t c d)

variable {a : S → ℝ}
theorem from_proof [Finite S] (w : Witness G i a) (ok : Rules G)
    (hi : ∀ s, a s ≤ 3) (t : Tree S) (p : preserves i a w.v t) :
    Security G i w.actor t none (bell i a t) := by
  obtain ⟨f⟩ := funding ok
  have safe : Safe G i w.actor t none := by
    intro E u e
    have h : run G i w.actor u 2 abs (w.cap f) 1 ≤ w.cap f :=
      fun s c d => (le_add_of_nonneg_left zero_le_one).trans (w.drift f u ok s c d)
    refine ⟨one i w.actor u 2 abs (w.cap f) t none e,?_⟩
    intro n
    exact one_mono _ _ _ (by norm_num) le_rfl
      ((run_mono _ _ _ _ (by norm_num) le_rfl (w.cap_pos f) n).trans
        (run_upper _ _ _ _ (by norm_num) h n)) t none e
  refine ⟨safe,?_⟩
  intro E u e
  exact (w.main_gain u t p e).trans ((safe u e).guarantee ok (w.gain u ok)
    (w.height ok hi))

theorem fixed_ceiling (ok : Rules G) (h : step G i a=a) (lo : ∀ s, -3 ≤ a s)
    (safe : Safe G i σ t c) :
    expected G i σ (oppose i a) t c () ≤ bell i a t := by
  have u : run G i σ (oppose i a) 2 (signed i) (flat a) 1 ≤ flat a :=
    fun s z _ => (challenge i a σ (G s) z).trans (congrFun h s).le
  have low : (-3:ℝ) • (1 : Price S C Unit) ≤ flat a := by
    intro z b e
    change (-3:ℝ)*1 ≤ a z
    rw [mul_one]
    exact lo _
  exact ((safe (oppose i a) ()).ceiling ok u low).trans (challenge i a σ t c)

def guarantees (G : Game S) (i : Bool) (t : Tree S) : Set ℝ :=
  {r | ∃ (C : Type) (σ : Actor S C) (c : C), Security G i σ t c r}

theorem optimal [Finite S] (w : Witness G i a) (ok : Rules G)
    (box : ∀ s, |a s| ≤ 3) (t : Tree S) (p : preserves i a w.v t) :
    Security G i w.actor t none (bell i a t) ∧
      IsGreatest (guarantees G i t) (bell i a t) := by
  have h := from_proof w ok (fun s => (abs_le.mp (box s)).2) t p
  refine ⟨h,⟨Mode,w.actor,none,h⟩,?_⟩
  rintro r ⟨C,σ,c,safe,earn⟩
  exact (earn (oppose i a) ()).trans (fixed_ceiling ok w.fixed
    (fun s => (abs_le.mp (box s)).1) safe)

#print axioms optimal
end
end DoubleSix.Cash.Entry
