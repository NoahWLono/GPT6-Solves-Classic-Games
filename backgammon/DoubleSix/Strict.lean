import DoubleSix.Germ

/-! A strict lower test vector exists arbitrarily close to the least
fixed point. No uniqueness, smoothness, or spectral hypothesis. -/
namespace DoubleSix.Strict
open Filter Topology Set Function
variable {S : Type} {F : (S → ℝ) → S → ℝ} {l a : S → ℝ}

noncomputable def charge (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
noncomputable def cut (F : (S → ℝ) → S → ℝ) (l : S → ℝ)
    (n : ℕ) (x : S → ℝ) (s : S) := max (l s) (F x s - charge n)

theorem pos (n : ℕ) : 0 < charge n := by unfold charge; positivity

theorem ordered (m : Monotone F) (l : S → ℝ) (n : ℕ) : Monotone (cut F l n) :=
  fun _ _ h s => max_le_max le_rfl (sub_le_sub_right (m h s) _)

theorem relax (F : (S → ℝ) → S → ℝ) (l : S → ℝ) : Monotone (cut F l) := by
  intro i j h x s
  have c : charge j ≤ charge i :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 1)
  exact max_le_max le_rfl (sub_le_sub_left c _)

theorem sites (m : Monotone F) (c : Continuous F) (lo : l ≤ a) (fixed : F a = a)
    (n : ℕ) : ∃ b, l ≤ b ∧ b ≤ a ∧ cut F l n b = b ∧
      ∀ y, l ≤ y → cut F l n y ≤ y → b ≤ y := by
  have con : Continuous (cut F l n) := by
    apply continuous_pi
    intro s
    exact continuous_const.max (((continuous_apply s).comp c).sub continuous_const)
  have lower : l ≤ cut F l n l := fun _ => le_max_left _ _
  have upper : cut F l n a ≤ a := by
    intro s
    unfold cut
    rw [fixed]
    exact max_le (lo s) (sub_le_self _ (pos n).le)
  have mon := ordered m l n
  obtain ⟨b,_,h⟩ := Extrema.bounds _ _ _ mon con lo lower upper
  refine ⟨b,h.ordered.1,h.ordered.2.1.trans h.ordered.2.2,h.lowEq,?_⟩
  intro y ly step
  apply le_of_tendsto h.lower
  apply Eventually.of_forall
  intro i
  induction i with
  | zero => exact ly
  | succ i ih => rw [iterate_succ_apply']; exact (mon ih).trans step

theorem approach (m : Monotone F) (c : Continuous F) (lo : l ≤ a) (init : l ≤ F l)
    (least : IsLeast {x | F x = x} a) :
    ∃ w : ℕ → S → ℝ, Tendsto w atTop (𝓝 a) ∧ ∀ n, w n ≤ a ∧ cut F l n (w n) = w n := by
  choose w hw using sites m c lo least.1
  have inc : Monotone w := by
    intro i j h
    exact (hw i).2.2.2 _ (hw j).1 ((relax F l h (w j)).trans (hw j).2.2.1.le)
  let v : S → ℝ := fun s => ⨆ n : ℕ, w n s
  have conv : Tendsto w atTop (𝓝 v) := by
    apply tendsto_pi_nhds.mpr
    intro s
    exact tendsto_atTop_ciSup (fun _ _ h => inc h s)
      ⟨a s,by rintro _ ⟨n,rfl⟩;exact (hw n).2.1 s⟩
  have low : l ≤ v := ge_of_tendsto conv (Eventually.of_forall fun n => (hw n).1)
  have high : v ≤ a := le_of_tendsto conv (Eventually.of_forall fun n => (hw n).2.1)
  have eq : F v = v := by
    funext s
    have lim := (tendsto_pi_nhds.mp (c.continuousAt.tendsto.comp conv) s).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
    have mx := (tendsto_const_nhds (x:=l s)).max lim
    rw [sub_zero,max_eq_right ((init.trans (m low)) s)] at mx
    apply tendsto_nhds_unique mx
    exact (tendsto_pi_nhds.mp conv s).congr
      (fun n => (congrFun (hw n).2.2.1 s).symm)
  have equal : v=a := le_antisymm high (least.2 eq)
  exact ⟨w,equal ▸ conv,fun n => ⟨(hw n).2.1,(hw n).2.2.1⟩⟩

variable [Fintype S]

theorem nearby {P : (S → ℝ) → Prop} (near : ∀ᶠ v in 𝓝 a, P v) :
    ∃ w : S → ℚ, P (fun i => (w i : ℝ)) := by
  obtain ⟨d,hd,ball⟩ := Metric.eventually_nhds_iff.mp near
  choose w hw using fun s => exists_rat_btwn (show a s < a s+d by linarith)
  refine ⟨w,ball ((dist_pi_lt_iff hd).mpr ?_)⟩
  intro s
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [(hw s).1,(hw s).2]

/-- Rational witnesses suffice even though F and a are defined over ℝ. -/
theorem witness (m : Monotone F) (c : Continuous F) (lo : ∀ s, l s < a s)
    (init : l ≤ F l) (least : IsLeast {x | F x = x} a)
    {P : (S → ℝ) → Prop} (near : ∀ᶠ v in 𝓝 a, P v) :
    ∃ w : S → ℚ, let v := fun i => (w i : ℝ)
      P v ∧ ∀ s, v s < a s ∧ v s < F v s := by
  obtain ⟨w,conv,h⟩ := approach m c (fun i => (lo i).le) init least
  obtain ⟨ε,ep,ball⟩ := Metric.eventually_nhds_iff.mp near
  have big : ∀ᶠ n in atTop, ∀ s, l s < w n s :=
    eventually_all.mpr fun s => tendsto_const_nhds.eventually_lt (tendsto_pi_nhds.mp conv s) (lo s)
  obtain ⟨n,b,inside⟩ := (big.and (conv.eventually (Metric.ball_mem_nhds a ep))).exists
  have good (s : S) : w n s < F (w n) s := by
    have z := congrFun (h n).2 s
    unfold cut at z
    rcases max_choice (l s) (F (w n) s - charge n) with e|e
    · exact False.elim ((b s).ne (e.symm.trans z))
    · exact (z.symm.trans e).trans_lt (sub_lt_self _ (pos n))
  have strict (s : S) : w n s < a s :=
    (good s).trans_le (((m (h n).1) s).trans (congrFun least.1 s).le)
  have safe : ∀ᶠ v in 𝓝 (w n), ∀ s, v s < a s ∧ v s < F v s := by
    apply eventually_all.mpr
    intro s
    have hs := (continuous_apply s (π:=fun _ : S => ℝ)).tendsto (w n)
    exact (hs.eventually_lt tendsto_const_nhds (strict s)).and
      (hs.eventually_lt (((continuous_apply s).comp c).tendsto (w n)) (good s))
  apply nearby (a:=w n) (P:=fun v => P v ∧ ∀ s, v s < a s ∧ v s < F v s)
  change w n ∈ Metric.ball a ε at inside
  filter_upwards [safe,Metric.isOpen_ball.mem_nhds inside] with v hv hv'
  exact ⟨ball hv',hv⟩

#print axioms witness
end DoubleSix.Strict
