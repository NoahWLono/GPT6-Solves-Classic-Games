import DoubleSix.CashClip

/-! Testing safety guarantees only against opponents who are themselves
safe gives the same prices. This does not assume uniform tail convergence
over all opponents. The opponent being truncated is fixed first. -/
namespace DoubleSix.Cash
open Filter Topology
noncomputable section
variable {S C D : Type} {G : Game S} {i : Bool} {σ : Actor S C} {τ : Actor S D}

theorem copy_one {K : Price S C (ℕ × D)} {L : Price S C D} {n : ℕ}
    (eq : ∀ s c d, K s c (n,d) = L s c d) (t : Tree S) (c : C) (d : D) :
    one i σ (clip τ) 2 (signed i) K t c (n+1,d) = one i σ τ 2 (signed i) L t c d := by
  induction t generalizing c d with
  | pay _ => rfl
  | next s => exact eq _ _ _
  | fork p l r x y =>
    simp only [one,clip,count,decideAt,Nat.succ_ne_zero,if_false]
    congr 1
    · exact x _ _
    exact y _ _
  | toss w l r x y =>
    simp only [one,clip,count]
    exact congrArg₂ w.mix (x _ _) (y _ _)
  | raise t h =>
    simp only [one,clip,count]
    exact congrArg (fun z => 2*z) (h _ _)

theorem copy_until (G : Game S) (i : Bool) (σ : Actor S C) (τ : Actor S D)
    (K : Price S C (ℕ × D)) (n : ℕ) (s : S) (c : C) (d : D) :
    run G i σ (clip τ) 2 (signed i) K n s c (n,d) =
      run G i σ τ 2 (signed i) (fun s c d => K s c (0,d)) n s c d := by
  induction n generalizing s c d with
  | zero => rfl
  | succ n ih => exact copy_one ih (G s) c d

theorem copy_bound (ok : Rules G) (i : Bool) (σ : Actor S C) (τ : Actor S D)
    (n m : ℕ) (s : S) (c : C) (d : D) :
    net G i σ (clip τ) (n+m) s c (n,d) ≤
      net G i σ τ n s c d + 3 * capital G i σ τ n s c d := by
  have a : (fun s c d => net G i σ (clip τ) m s c (0,d)) ≤
      (3:ℝ) • (1 : Price S C D) := by
    intro z e j
    change _ ≤ 3*1
    rw [mul_one]
    exact clip_zero_tail σ τ ok i m z e j
  unfold net paid
  rw [run_comp,copy_until,split G i σ τ]
  exact add_le_add le_rfl (residual G i σ τ n a s c d)

variable {s : S} {c : C} {d : D}

theorem copied (ok : Rules G) (safe : Safe G i σ s c)
    (τ : Actor S D) (d : D) (n : ℕ) :
    expected G i σ (clip τ) s c (n,d) ≤
      net G i σ τ n s c d + 3 * capital G i σ τ n s c d := by
  have h := (safe (clip τ) (n,d)).net_limit.comp (tendsto_add_atTop_nat n)
  apply le_of_tendsto h
  apply Eventually.of_forall
  intro m
  change net G i σ (clip τ) (m+n) s c (n,d) ≤ _
  rw [Nat.add_comm]
  exact copy_bound ok i σ τ n m s c d

theorem protected_iff (ok : Rules G) {r : ℝ} :
    Security G i σ s c r ↔ Safe G i σ s c ∧
      ∀ {E : Type} (η : Actor S E) (e : E), Safe G (!i) η s e →
        r ≤ expected G i σ η s c e := by
  constructor
  · rintro ⟨h,q⟩
    exact ⟨h,fun t b _ => q t b⟩
  rintro ⟨h,q⟩
  refine ⟨h,?_⟩
  intro E t b
  have p := h t b
  have lim := p.net_limit.add ((p.vanish ok).const_mul 3)
  rw [mul_zero,add_zero] at lim
  apply ge_of_tendsto lim
  exact Eventually.of_forall fun n =>
    (q _ _ (clip_safe t ok (!i) n s b)).trans (copied ok h t b n)

#print axioms protected_iff
end
end DoubleSix.Cash
