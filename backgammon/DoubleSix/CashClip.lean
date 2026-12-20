import DoubleSix.CashOptimal

/-! Copy an arbitrary player for n turns, then cease offering and pass
all offers. The resulting player is safe, regardless of the memory
and randomization of the strategy being copied. -/
namespace DoubleSix.Cash
noncomputable section
variable {S C D : Type} {G : Game S} {i : Bool} (σ : Actor S C) (τ : Actor S D)

def count (n : ℕ) : Tree S → ℕ
| .next _ => n-1
| _ => n

def clip : Actor S (ℕ × C) where
  pick k t := if k.1=0 then Prob.left else σ.pick k.2 t
  update k t b := (count k.1 t,σ.update k.2 t b)

def ceiling (n : ℕ) := (2:ℝ)^n * 3

theorem large (n : ℕ) : 3 ≤ ceiling n := by
  have h : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
  unfold ceiling
  linarith

theorem clip_idle {K : Price S (ℕ × C) D} (cost : ∀ s c d, K s (0,c) d ≤ 3)
    (t : Tree S) (v : valid t) (q : quiet i t) (c : C) (d : D) :
    one i (clip σ) τ 2 abs K t (0,c) d ≤ 3 := by
  induction t generalizing c d with
  | pay _ => exact v.2
  | next s => exact cost _ _ _
  | fork p l r x y =>
    by_cases h : p=i
    · simp only [one,decideAt,if_pos h,clip,if_true,Prob.use_left,count]
      exact x v.1 q.1 _ _
    simp only [one,clip,count]
    exact Prob.upper _ (x v.1 q.1 _ _) (y v.2 (q.2 h) _ _)
  | toss w l r x y =>
    simp only [one,clip,count]
    exact w.upper (x v.1 q.1 _ _) (y v.2 q.2 _ _)
  | raise _ _ => exact q.elim

theorem clip_move {K : Price S (ℕ × C) D} (n : ℕ)
    (cost : ∀ s c d, K s (n,c) d ≤ ceiling n)
    (t : Tree S) (c : C) (d : D) :
    one i (clip σ) τ 2 abs K t (n+1,c) d ≤ cash (fun _ => ceiling n) t := by
  unfold cash
  induction t generalizing c d with
  | pay _ => exact le_rfl
  | next _ => exact cost _ _ _
  | fork _ _ _ x y =>
    simp only [one,clip,count,worst]
    exact Prob.upper _ (le_max_of_le_left (x _ _)) (le_max_of_le_right (y _ _))
  | toss w l r x y =>
    simp only [one,clip,count,worst]
    exact w.mono (x _ _) (y _ _)
  | raise _ h =>
    simp only [one,clip,count,worst]
    exact mul_le_mul_of_nonneg_left (h _ _) (by norm_num)

theorem clip_bound (ok : Rules G) (i : Bool) (u n : ℕ) (s : S) (c : C) (d : D) :
    gross G i (clip σ) τ u s (n,c) d ≤ ceiling n := by
  induction u generalizing n s c d with
  | zero => exact (by norm_num : (0:ℝ) ≤ 3).trans (large n)
  | succ u ih =>
    cases n with
    | zero =>
      have a : ceiling 0 = 3 := by norm_num [ceiling]
      rw [a]
      exact clip_idle σ τ (i:=i) (K:=gross G i (clip σ) τ u)
        (fun s c d => (ih 0 s c d).trans a.le) _ (ok.awards _) (ok.closed i _) c d
    | succ n =>
      have a : ceiling (n+1) = 2*ceiling n := by unfold ceiling;rw [pow_succ'];ring
      rw [a]
      exact (clip_move σ τ (i:=i) (K:=gross G i (clip σ) τ u) n (ih n) _ c d).trans
        (ok.budget _ (large n) s)

theorem clip_safe (ok : Rules G) (i : Bool) (n : ℕ) (s : S) (c : C) :
    Safe G i (clip σ) s (n,c) := by
  intro D t d
  exact ⟨ceiling n,fun u => clip_bound σ t ok i u n s c d⟩

theorem clip_zero_tail (ok : Rules G) (i : Bool) (u : ℕ) (s : S) (c : C) (d : D) :
    net G i σ (clip τ) u s c (0,d) ≤ 3 := by
  have a : signed i ≤ abs := fun x => (le_abs_self _).trans (abs_signed i x).le
  have b := clip_bound τ σ ok (!i) u 0 s d c
  rw [gross_flip,show ceiling 0 = 3 by norm_num [ceiling]] at b
  exact (run_mono G i σ (clip τ) (K:=0) (L:=0) (by norm_num : (0:ℝ) ≤ 2)
    a le_rfl u s c (0,d)).trans b

#print axioms clip_safe
end
end DoubleSix.Cash
