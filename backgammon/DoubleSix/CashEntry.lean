import DoubleSix.CashLaw

/-! Values at arbitrary finite entry trees. This includes starting with
a known roll, a pending offer, or the unequal opening lottery. -/
namespace DoubleSix.Cash.Entry
open Filter Topology Set
noncomputable section
variable {S C D : Type} (G : Game S) (i : Bool) (σ : Actor S C) (τ : Actor S D)

def charge (f : ℝ → ℝ) (n : ℕ) := one i σ τ 2 f (paid G i σ τ f n)
def gross := charge G i σ τ abs
def net := charge G i σ τ (signed i)
def capital (n : ℕ) := one i σ τ 2 0 (Cash.capital G i σ τ n)

def Integrable (t : Tree S) (c : C) (d : D) := ∃ B, ∀ n, gross G i σ τ n t c d ≤ B
def expected (t : Tree S) (c : C) (d : D) := limUnder atTop (fun n => net G i σ τ n t c d)

def Safe (G : Game S) (i : Bool) (σ : Actor S C) (t : Tree S) (c : C) : Prop :=
  ∀ {Y : Type} (η : Actor S Y) (y : Y), Integrable G i σ η t c y

def Security (G : Game S) (i : Bool) (σ : Actor S C) (t : Tree S) (c : C) (r : ℝ) : Prop :=
  Safe G i σ t c ∧ ∀ {Y : Type} (η : Actor S Y) (y : Y), r ≤ expected G i σ η t c y

theorem inc {f : ℝ → ℝ} (p : 0 ≤ f) (t : Tree S) (c : C) (d : D) :
    Monotone (fun n => charge G i σ τ f n t c d) :=
  fun _ _ le => one_mono _ _ _ (by norm_num) le_rfl (paid_inc G i σ τ p le) _ _ _

theorem mono {f g : ℝ → ℝ} (le : f ≤ g) (n : ℕ) (t : Tree S) (c : C) (d : D) :
    charge G i σ τ f n t c d ≤ charge G i σ τ g n t c d :=
  one_mono _ _ _ (by norm_num) le
    (run_mono G i σ τ (by norm_num) le le_rfl n) _ _ _

theorem add (f g : ℝ → ℝ) (n : ℕ) (t : Tree S) (c : C) (d : D) :
    charge G i σ τ (f+g) n t c d =
      charge G i σ τ f n t c d + charge G i σ τ g n t c d := by
  have eq := run_add G i σ τ 2 f g 0 0 n
  rw [zero_add] at eq
  unfold charge paid
  rw [eq,one_add]

variable {G i σ τ} {t : Tree S} {c : C} {d : D}

theorem Integrable.gross_limit (h : Integrable G i σ τ t c d) :
    ∃ B, Tendsto (fun n => gross G i σ τ n t c d) atTop (𝓝 B) := by
  obtain ⟨B,m⟩ := h
  exact ⟨_,tendsto_atTop_ciSup (inc G i σ τ (f:=abs) (fun _ => abs_nonneg _) t c d)
    ⟨B,by rintro _ ⟨k,rfl⟩;exact m k⟩⟩

theorem Integrable.net_limit (h : Integrable G i σ τ t c d) :
    Tendsto (fun n => net G i σ τ n t c d) atTop (𝓝 (expected G i σ τ t c d)) := by
  have a : (0 : ℝ → ℝ) ≤ abs + signed i := by
    intro x
    exact neg_le_iff_add_nonneg.mp ((neg_le_abs (signed i x)).trans (abs_signed i x).le)
  have p : signed i ≤ abs := fun x => (le_abs_self _).trans (abs_signed i x).le
  obtain ⟨B,v⟩ := h.gross_limit
  obtain ⟨M,u⟩ := h
  let f := fun n => charge G i σ τ (abs + signed i) n t c d
  have high (n : ℕ) : f n ≤ M+M := by
    unfold f
    rw [add]
    exact add_le_add (u n) ((mono G i σ τ p n t c d).trans (u n))
  have w := (tendsto_atTop_ciSup (inc G i σ τ a t c d) ⟨M+M,
    by rintro _ ⟨k,rfl⟩; exact high k⟩).sub v
  have lim : Tendsto (fun n => net G i σ τ n t c d) atTop (𝓝 ((⨆ n, f n)-B)) := by
    apply w.congr
    intro n
    simp only [net,gross,add,add_sub_cancel_left]
  unfold expected
  rw [lim.limUnder_eq]
  exact lim

theorem Integrable.vanish (h : Integrable G i σ τ t c d) (ok : Rules G) :
    Tendsto (fun n => capital G i σ τ n t c d) atTop (𝓝 0) := by
  obtain ⟨M,δ,p,v⟩ := block ok i σ τ
  obtain ⟨B,x⟩ := h.gross_limit
  have y := ((x.comp (tendsto_add_atTop_nat M)).sub x).div_const δ
  rw [sub_self,zero_div] at y
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds y
    (fun n => one_pos i σ τ (by norm_num) le_rfl (capital_pos n) _ _ _) ?_
  intro n
  have z := one_mono i σ τ (by norm_num : (0:ℝ) ≤ 2)
    (le_refl (abs : ℝ → ℝ)) (v n) t c d
  have eq := one_add i σ τ 2 abs 0 (Cash.gross G i σ τ n)
    (δ • Cash.capital G i σ τ n) t c d
  have mul := one_scale i σ τ 2 δ 0 (Cash.capital G i σ τ n) t c d
  rw [add_zero] at eq
  rw [smul_zero] at mul
  rw [eq,mul] at z
  rw [le_div_iff₀ p,mul_comm]
  exact le_sub_iff_add_le'.mpr z

theorem Integrable.opposite (h : Integrable G i σ τ t c d) :
    expected G (!i) τ σ t d c = -expected G i σ τ t c d := by
  have neg : signed (!i) = (-1:ℝ) • signed i := by funext r; simp [flip]
  have eq (n : ℕ) : net G (!i) τ σ n t d c = - net G i σ τ n t c d := by
    unfold net charge
    have k : paid G (!i) τ σ (signed (!i)) n = rev ((-1:ℝ) • Cash.net G i σ τ n) := by
      funext s b a
      simp only [rev,Pi.smul_apply,smul_eq_mul,neg_one_mul]
      exact net_flip G i σ τ n s a b
    rw [k,one_flip,neg,one_scale,neg_one_mul]
    rfl
  have lim : Tendsto (fun n => net G (!i) τ σ n t d c) atTop
      (𝓝 (-expected G i σ τ t c d)) := h.net_limit.neg.congr fun n => (eq n).symm
  exact lim.limUnder_eq

#print axioms Integrable.vanish
end
end DoubleSix.Cash.Entry
