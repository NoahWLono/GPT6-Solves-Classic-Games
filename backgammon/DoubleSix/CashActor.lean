import DoubleSix.CashTree

/-! Public, perfect-recall strategies and their finite expectations.
C and D need not be finite. A list of (subtree, outgoing bit) pairs
retains the entire public history from a fixed root. -/
namespace DoubleSix.Cash
noncomputable section

structure Actor (S C : Type) where
  pick : C → Tree S → Prob
  update : C → Tree S → Bool → C

variable {S C D : Type}
abbrev History (S : Type) := List (Tree S × Bool)
def remembers (f : History S → Tree S → Prob) : Actor S (History S) :=
  ⟨f,fun h t b => (t,b)::h⟩

abbrev Price (S C D : Type) := S → C → D → ℝ
def flat (x : S → ℝ) : Price S C D := fun s _ _ => x s

variable (i : Bool) (σ : Actor S C) (τ : Actor S D)
def decideAt (p : Bool) (t : Tree S) (c : C) (d : D) :=
  if p=i then σ.pick c t else τ.pick d t

/-- Probability true means left at a binary split. At a unary node
the only outgoing bit is true. q is 2 for prices, 1 for probability. -/
def one (q : ℝ) (f : ℝ → ℝ) (K : Price S C D) : Tree S → C → D → ℝ
| .pay x,_,_ => f x
| .next s,c,d => K s (σ.update c (.next s) true) (τ.update d (.next s) true)
| .fork p l r,c,d =>
    let t := Tree.fork p l r
    (decideAt i σ τ p t c d).mix
      (one q f K l (σ.update c t true) (τ.update d t true))
      (one q f K r (σ.update c t false) (τ.update d t false))
| .toss w l r,c,d =>
    let t := Tree.toss w l r
    w.mix (one q f K l (σ.update c t true) (τ.update d t true))
      (one q f K r (σ.update c t false) (τ.update d t false))
| .raise t,c,d =>
    q * one q f K t (σ.update c (.raise t) true) (τ.update d (.raise t) true)

variable {q : ℝ} {f g : ℝ → ℝ} {K L : Price S C D}

theorem one_mono (p : 0 ≤ q) (a : f ≤ g) (b : K ≤ L) (t : Tree S) (c : C) (d : D) :
    one i σ τ q f K t c d ≤ one i σ τ q g L t c d := by
  induction t generalizing c d with
  | pay r => exact a _
  | next s => exact b _ _ _
  | fork j l r x y => simp only [one]; exact Prob.mono _ (x _ _) (y _ _)
  | toss w l r x y => simp only [one]; exact w.mono (x _ _) (y _ _)
  | raise t x => simp only [one]; exact mul_le_mul_of_nonneg_left (x _ _) p

theorem one_worst (p : 0 ≤ q) (f : ℝ → ℝ) (v : S → ℝ) (b : K ≤ flat v)
    (t : Tree S) (c : C) (d : D) : one i σ τ q f K t c d ≤ worst q f v t := by
  induction t generalizing c d with
  | pay _ => exact le_rfl
  | next s => exact b _ _ _
  | fork j l r x y =>
    simp only [one,worst]
    exact Prob.upper _ (le_max_of_le_left (x _ _)) (le_max_of_le_right (y _ _))
  | toss w l r x y => simp only [one,worst];exact w.mono (x _ _) (y _ _)
  | raise t x => simp only [one,worst];exact mul_le_mul_of_nonneg_left (x _ _) p

theorem one_add (q : ℝ) (f g : ℝ → ℝ) (K L : Price S C D) (t : Tree S) (c : C) (d : D) :
    one i σ τ q (f+g) (K+L) t c d = one i σ τ q f K t c d + one i σ τ q g L t c d := by
  induction t generalizing c d with
  | pay _ | next _ => rfl
  | fork _ _ _ x y | toss _ _ _ x y => simp only [one,x,y,Prob.add]
  | raise _ x => simp only [one,x,mul_add]

theorem one_scale (q z : ℝ) (f : ℝ → ℝ) (K : Price S C D) (t : Tree S) (c : C) (d : D) :
    one i σ τ q (z • f) (z • K) t c d = z * one i σ τ q f K t c d := by
  induction t generalizing c d with
  | pay _ | next _ => rfl
  | fork _ _ _ x y | toss _ _ _ x y => simp only [one,x,y,Prob.mul]
  | raise _ x => simp only [one,x]; rw [mul_left_comm]

@[simp] theorem one_zero (q : ℝ) (t : Tree S) (c : C) (d : D) :
    one i σ τ q 0 0 t c d = 0 := by
  simpa only [zero_smul,zero_mul] using one_scale i σ τ q 0 0 0 t c d

theorem one_pos (p : 0 ≤ q) (a : 0 ≤ f) (b : 0 ≤ K) (t : Tree S) (c : C) (d : D) :
    0 ≤ one i σ τ q f K t c d :=
  (one_zero i σ τ q t c d).ge.trans (one_mono i σ τ p a b t c d)

theorem decide_flip (p : Bool) (t : Tree S) (c : C) (d : D) :
    decideAt (!i) τ σ p t d c = decideAt i σ τ p t c d := by
  cases p <;> cases i <;> rfl

def rev (K : Price S C D) : Price S D C := fun s d c => K s c d

theorem one_flip (q : ℝ) (f : ℝ → ℝ) (K : Price S C D) (t : Tree S) (c : C) (d : D) :
    one (!i) τ σ q f (rev K) t d c = one i σ τ q f K t c d := by
  induction t generalizing c d with
  | pay _ | next _ => rfl
  | fork _ _ _ x y | toss _ _ _ x y => simp only [one,x,y,decide_flip]
  | raise _ x => simp only [one,x]

end
end DoubleSix.Cash
