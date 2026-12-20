import DoubleSix.CashLarge

/-! Monotone convergence for the absolute payouts beyond a cube
threshold. Zero threshold recovers the full absolute payoff. -/
namespace DoubleSix.Cash
open Filter Topology
noncomputable section
variable {S C D : Type} (i : Bool) (σ : Actor S C) (τ : Actor S D) (G : Game S)

theorem threshold_zero (K : ℕ → Price S C D) (t : Tree S) (c : C) (d : D) :
    threshold i σ τ K t 0 c d = one i σ τ 2 abs (K 0) t c d := by
  induction t generalizing c d with
  | pay _ | next _ => simp [threshold,one]
  | fork _ _ _ x y | toss _ _ _ x y => simp only [threshold,one,x,y]
  | raise _ x => simp only [threshold,one,Nat.zero_sub,x]

theorem portion_zero (n : ℕ) : portion i σ τ G n 0 = gross G i σ τ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s c d
    simp only [portion,threshold_zero,ih]
    rfl

theorem threshold_pos (K : ℕ → Price S C D) (p : 0 ≤ K) (t : Tree S) (k : ℕ) (c : C) (d : D) :
    0 ≤ threshold i σ τ K t k c d := by
  induction t generalizing k c d with
  | pay x => simp only [threshold]; split <;> simp
  | next s => exact p _ _ _ _
  | fork _ _ _ x y | toss _ _ _ x y =>
    simp only [threshold]; exact Prob.lower _ (x _ _ _) (y _ _ _)
  | raise t x =>
    rw [threshold]
    exact mul_nonneg (by norm_num) (x _ _ _)

theorem threshold_mono {K L : ℕ → Price S C D} (p : K ≤ L) (t : Tree S) (k : ℕ) (c : C) (d : D) :
    threshold i σ τ K t k c d ≤ threshold i σ τ L t k c d := by
  induction t generalizing k c d with
  | pay x => exact le_rfl
  | next s => exact p _ _ _ _
  | fork _ _ _ x y | toss _ _ _ x y =>
    simp only [threshold]; exact Prob.mono _ (x _ _ _) (y _ _ _)
  | raise t x =>
    rw [threshold,threshold]
    exact mul_le_mul_of_nonneg_left (x _ _ _) (by norm_num)

theorem portion_mono : Monotone (portion i σ τ G) := by
  apply monotone_nat_of_le_succ
  intro n
  induction n with
  | zero => exact fun k s c d => threshold_pos i σ τ _ le_rfl (G s) k c d
  | succ n ih => exact fun k s c d => threshold_mono i σ τ ih (G s) k c d

theorem threshold_total (q B : ℝ) (pq : 2 ≤ q) (s : S) (c : C) (d : D)
    (h : ∀ n, run G i σ τ q abs 0 n s c d ≤ B) (k : ℕ) :
    Tendsto (fun n => portion i σ τ G n k s c d) atTop (𝓝 (largePaid i σ τ G s c d k)) ∧
    largePaid i σ τ G s c d k ≤ (2/q)^k*B := by
  have p : 0 ≤ q := by linarith
  have u (n : ℕ) : portion i σ τ G n k s c d ≤ (2/q)^k*B :=
    (portion_bound i σ τ G pq n k s c d).trans
      (mul_le_mul_of_nonneg_left (h n) (by positivity))
  exact ⟨tendsto_atTop_ciSup (fun _ _ e => portion_mono i σ τ G e k s c d)
    ⟨_,by rintro _ ⟨n,rfl⟩;exact u n⟩,ciSup_le u⟩

#print axioms portion_zero
#print axioms threshold_total
end
end DoubleSix.Cash
