import DoubleSix.CashDrift

/-! The memory after a reserve switch is bounded. An explicit geometric
tail in expected stake follows from a bounded strict budget. -/
namespace DoubleSix.Cash
noncomputable section
variable {S D : Type} {G : Game S} {i : Bool} {a : S → ℝ}

theorem Funds.grows (f : Funds G) : Monotone f.amount := by
  apply monotone_nat_of_le_succ
  intro n
  rw [Funds.amount]
  linarith [f.size n]

namespace Witness
variable (w : Witness G i a) (f : Funds G) (τ : Actor S D)

def possible : Mode → Prop
| none => True
| some n => n ≤ w.n+1

theorem stays (c : Mode) (t : Tree S) (b : Bool) (h : w.possible c) :
    w.possible (w.actor.update c t b) := by
  cases c with
  | none =>
    cases t <;> try exact h
    simp only [actor,watch,monitor]
    split_ifs <;> simp [possible]
  | some n =>
    cases t <;> try exact h
    exact (Nat.sub_le _ _).trans h

def limit := max (f.amount (w.n+1)) (7*w.rate f)

theorem ample : 3 ≤ w.limit f := le_max_of_le_left (f.size _)

theorem bounded (lo : initial ≤ w.v) (hi : ∀ s, a s ≤ 3) (s : S) (c : Mode) (d : D)
    (h : w.possible c) : w.cap f s c d ≤ w.limit f := by
  cases c with
  | none =>
    have x : -4 ≤ w.v s := lo s
    apply le_max_of_le_right
    change w.rate f * (a s-w.v s) ≤ 7 * w.rate f
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [hi s]) (w.positive f).le
  | some n => exact le_max_of_le_left ((f.upper _ _).trans (f.grows h))

include τ in
theorem min_charge (ok : Rules G) : (1 : Price S Mode D) ≤ w.cap f := by
  intro s c d
  have b := w.drift f τ ok s c d
  exact le_trans (le_add_of_nonneg_right
    (one_pos _ _ _ (by norm_num) (fun x => abs_nonneg x) (w.cap_pos f) _ _ _)) b

def ratio := 1 - 1/w.limit f

theorem range : 0 ≤ w.ratio f ∧ w.ratio f < 1 := by
  have p : 0 < w.limit f := by linarith [w.ample f]
  exact ⟨sub_nonneg.mpr ((div_le_one p).mpr (by linarith [w.ample f])),
    sub_lt_self _ (by positivity)⟩

theorem immediate (ok : Rules G) (lo : initial ≤ w.v) (hi : ∀ s, a s ≤ 3)
    (s : S) (c : Mode) (d : D) (h : w.possible c) :
    one i w.actor τ 2 0 (w.cap f) (G s) c d ≤ w.ratio f * w.cap f s c d := by
  apply (one_mono i w.actor τ (by norm_num : (0:ℝ) ≤ 2)
    (show (0 : ℝ → ℝ) ≤ abs from fun x => abs_nonneg x) le_rfl (G s) c d).trans
  have p : 0 < w.limit f := by linarith [w.ample f]
  have b : 1/w.limit f * w.cap f s c d ≤ 1 := by
    rw [div_mul_eq_mul_div,one_mul]
    exact (div_le_one p).mpr (w.bounded f lo hi s c d h)
  rw [ratio,sub_mul,one_mul]
  linarith only [b,w.drift f τ ok s c d]

theorem restricted {K L : Price S Mode D}
    (ord : ∀ s c d, w.possible c → K s c d ≤ L s c d)
    (t : Tree S) (c : Mode) (d : D) (h : w.possible c) :
    one i w.actor τ 2 0 K t c d ≤ one i w.actor τ 2 0 L t c d := by
  induction t generalizing c d with
  | pay _ => exact le_rfl
  | next s => exact ord s _ _ (w.stays _ _ _ h)
  | fork p l r x y | toss p l r x y =>
    simp only [one]
    exact Prob.mono _ (x _ _ (w.stays _ _ _ h)) (y _ _ (w.stays _ _ _ h))
  | raise t x =>
    simp only [one]
    exact mul_le_mul_of_nonneg_left (x _ _ (w.stays _ _ _ h)) (by norm_num)

#print axioms immediate
#print axioms restricted
end Witness
end
end DoubleSix.Cash
