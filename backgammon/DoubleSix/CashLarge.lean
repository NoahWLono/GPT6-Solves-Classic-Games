import DoubleSix.CashStake

/-! Count the absolute realized payment only on paths with at
least k accepted doubles. Compute all finite-horizon tails against
arbitrary opposing strategies. -/
namespace DoubleSix.Cash
noncomputable section
variable {S C D : Type} (i : Bool) (σ : Actor S C) (τ : Actor S D)

def threshold (K : ℕ → Price S C D) : Tree S → ℕ → C → D → ℝ
| .pay x,k,_,_ => if k=0 then |x| else 0
| .next s,k,c,d => K k s (σ.update c (.next s) true) (τ.update d (.next s) true)
| .fork p l r,k,c,d =>
  let t := Tree.fork p l r
  (decideAt i σ τ p t c d).mix
    (threshold K l k (σ.update c t true) (τ.update d t true))
    (threshold K r k (σ.update c t false) (τ.update d t false))
| .toss w l r,k,c,d =>
  let t := Tree.toss w l r
  w.mix (threshold K l k (σ.update c t true) (τ.update d t true))
    (threshold K r k (σ.update c t false) (τ.update d t false))
| .raise t,k,c,d =>
  2*threshold K t (k-1) (σ.update c (.raise t) true) (τ.update d (.raise t) true)

theorem threshold_bound {q : ℝ} (h : 2 ≤ q) (K : ℕ → Price S C D) (L : Price S C D)
    (pos : 0 ≤ L) (b : ∀ k s c d, K k s c d ≤ (2/q)^k*L s c d)
    (t : Tree S) (k : ℕ) (c : C) (d : D) :
    threshold i σ τ K t k c d ≤ (2/q)^k*one i σ τ q abs L t c d := by
  have p : 0 < q := by linarith
  have z (t : Tree S) (c : C) (d : D) : 0 ≤ one i σ τ q abs L t c d :=
    one_pos i σ τ p.le abs_nonneg pos t c d
  induction t generalizing k c d with
  | pay x =>
    simp only [threshold,one]
    split
    next e => simp [e]
    exact mul_nonneg (by positivity) (abs_nonneg _)
  | next s => exact b _ _ _ _
  | fork _ _ _ x y | toss _ _ _ x y =>
    simp only [threshold,one,← Prob.mul]
    exact Prob.mono _ (x _ _ _) (y _ _ _)
  | raise t x =>
    rw [threshold,one]
    apply (mul_le_mul_of_nonneg_left (x _ _ _) (by norm_num : (0:ℝ) ≤ 2)).trans
    cases k with
    | zero =>
      simp only [Nat.zero_sub,pow_zero,one_mul]
      exact mul_le_mul_of_nonneg_right h (z _ _ _)
    | succ k =>
      rw [Nat.add_sub_cancel,pow_succ]
      exact le_of_eq (by field_simp; ring)

variable (G : Game S)

def portion : ℕ → ℕ → Price S C D
| 0 => fun _ => 0
| n+1 => fun k s => threshold i σ τ (portion n) (G s) k

theorem portion_bound {q : ℝ} (h : 2 ≤ q) (n k : ℕ) (s : S) (c : C) (d : D) :
    portion i σ τ G n k s c d ≤ (2/q)^k*run G i σ τ q abs 0 n s c d := by
  induction n generalizing k s c d with
  | zero => simp [portion,run]
  | succ n ih =>
    exact threshold_bound _ _ _ h _ _ (run_pos _ _ _ _ (by linarith) abs_nonneg le_rfl n)
      ih _ k c d

def largePaid (s : S) (c : C) (d : D) (k : ℕ) := ⨆ n, portion i σ τ G n k s c d

#print axioms portion_bound
end
end DoubleSix.Cash
