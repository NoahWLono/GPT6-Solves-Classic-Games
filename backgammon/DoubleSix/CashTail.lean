import DoubleSix.CashRun

/-! Absolute integrability forces the remaining expected capital to
vanish. A fixed fraction of each live stake must be realized in the
next block under any pair of policies. -/
namespace DoubleSix.Cash
open Filter Topology Set Function
noncomputable section
variable {S C D : Type} {G : Game S} {i : Bool} {σ : Actor S C} {τ : Actor S D}

theorem one_mass (t : Tree S) (c : C) (d : D) : one i σ τ 1 1 1 t c d = 1 := by
  induction t generalizing c d with
  | pay | next => rfl
  | fork _ _ _ a b | toss _ _ _ a b => simp only [one,a,b,Prob.common]
  | raise _ h => simp only [one,h,one_mul]

theorem total (n : ℕ) : run G i σ τ 1 1 1 n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s c d
    rw [run,ih]
    exact one_mass _ _ _

theorem entry {K L : Price S C D} (pos : 0 ≤ K) (le : K ≤ L)
    {t : Tree S} (h : valid t) (c : C) (d : D) :
    one i σ τ 1 1 K t c d ≤ one i σ τ 2 abs L t c d := by
  induction t generalizing c d with
  | pay r => exact h.1
  | next s => exact le _ _ _
  | fork _ _ _ x y | toss _ _ _ x y =>
    simp only [one]
    exact Prob.mono _ (x h.1 _ _) (y h.2 _ _)
  | raise t x =>
    simp only [one]
    exact mul_le_mul (by norm_num) (x h _ _) (one_pos _ _ _ zero_le_one (fun _ => zero_le_one) pos _ _ _)
      (by norm_num)

theorem realized (ok : Rules G) (n : ℕ) :
    run G i σ τ 1 1 0 n ≤ gross G i σ τ n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact fun s c d => entry (run_pos _ _ _ _ zero_le_one (fun _ => zero_le_one) le_rfl _) ih
      (ok.awards s) c d

theorem mass_bound (n : ℕ) : mass G i σ τ n ≤ flat (survive G n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    intro s c d
    unfold flat survive
    rw [iterate_succ_apply']
    exact one_worst _ _ _ zero_le_one _ _ ih _ _ _

theorem mass_pos (n : ℕ) : 0 ≤ mass G i σ τ n :=
  run_pos _ _ _ _ zero_le_one le_rfl (fun _ _ _ => zero_le_one) n

theorem capital_pos (n : ℕ) : 0 ≤ capital G i σ τ n :=
  run_pos _ _ _ _ (by norm_num) le_rfl (fun _ _ _ => zero_le_one) n

theorem gross_pos (n : ℕ) : 0 ≤ gross G i σ τ n :=
  run_pos _ _ _ _ (by norm_num) (fun x => abs_nonneg x) le_rfl n

theorem payment (ok : Rules G) : ∃ M : ℕ, ∃ δ : ℝ, 0 < δ ∧
    δ • (1 : Price S C D) ≤ gross G i σ τ M := by
  obtain ⟨M,r,p,b⟩ := ok.stops
  refine ⟨M,1-r,sub_pos.mpr p,?_⟩
  intro s c d
  have h := congrFun (congrFun (congrFun (total (G:=G) (i:=i) (σ:=σ) (τ:=τ) M) s) c) d
  rw [split G i σ τ] at h
  change run G i σ τ 1 1 0 M s c d + mass G i σ τ M s c d = 1 at h
  have u : mass G i σ τ M s c d ≤ r := (mass_bound M s c d).trans (b s)
  change (1-r) * 1 ≤ _
  rw [mul_one]
  exact le_trans (by linarith only [u,h]) (realized ok M s c d)

theorem block (ok : Rules G) (i : Bool) (σ : Actor S C) (τ : Actor S D) :
    ∃ M : ℕ, ∃ δ : ℝ, 0 < δ ∧ ∀ n,
      gross G i σ τ n + δ • capital G i σ τ n ≤ gross G i σ τ (n+M) := by
  obtain ⟨M,δ,p,u⟩ := payment (i:=i) (σ:=σ) (τ:=τ) ok
  refine ⟨M,δ,p,?_⟩
  intro n
  unfold gross paid
  rw [run_comp,split G i σ τ 2 abs (run G i σ τ 2 abs 0 M)]
  have h := run_scale G i σ τ 2 δ 0 1 n
  rw [smul_zero] at h
  have q := h.ge.trans (run_mono G i σ τ (by norm_num) le_rfl u n)
  exact fun s c d => add_le_add (le_refl (run G i σ τ 2 abs 0 n s c d)) (q s c d)

def Integrable (G : Game S) (i : Bool) (σ : Actor S C) (τ : Actor S D)
    (s : S) (c : C) (d : D) := ∃ B, ∀ n, gross G i σ τ n s c d ≤ B

variable {s : S} {c : C} {d : D}

theorem Integrable.flip (h : Integrable G i σ τ s c d) : Integrable G (!i) τ σ s d c := by
  obtain ⟨B,h⟩ := h
  exact ⟨B,fun n => (gross_flip _ _ _ _ _ _ _ _).le.trans (h n)⟩

theorem Integrable.gross_limit (h : Integrable G i σ τ s c d) :
    ∃ B, Tendsto (fun n => gross G i σ τ n s c d) atTop (𝓝 B) := by
  obtain ⟨B,b⟩ := h
  have m : Monotone (fun n => gross G i σ τ n s c d) :=
    fun _ _ le => paid_inc _ _ _ _ (fun x => abs_nonneg x) le s c d
  exact ⟨_,tendsto_atTop_ciSup m ⟨B,by rintro _ ⟨k,rfl⟩;exact b k⟩⟩

theorem Integrable.vanish (h : Integrable G i σ τ s c d) (ok : Rules G) :
    Tendsto (fun n => capital G i σ τ n s c d) atTop (𝓝 0) := by
  obtain ⟨M,δ,p,hb⟩ := block ok i σ τ
  obtain ⟨B,x⟩ := h.gross_limit
  have t := ((x.comp (tendsto_add_atTop_nat M)).sub x).div_const δ
  rw [sub_self,zero_div] at t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t
    (fun n => capital_pos n s c d) ?_
  intro n
  rw [le_div_iff₀ p,mul_comm]
  exact le_sub_iff_add_le'.mpr (hb n s c d)

#print axioms Integrable.vanish
end
end DoubleSix.Cash
