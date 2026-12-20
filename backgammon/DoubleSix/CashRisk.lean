import DoubleSix.CashTree

/-! A uniform finite-block stopping bound gives a single positive
potential for all choices, with one unit of decrease per turn. -/
namespace DoubleSix.Cash
open Function
noncomputable section
variable {S : Type} {G : Game S} {u v : S → ℝ}

theorem risk_add (u v : S → ℝ) (t : Tree S) :
    risk (u+v) t ≤ risk u t + risk v t := by
  unfold risk
  induction t with
  | pay a => simp [worst]
  | next s => exact le_rfl
  | fork _ l r a b =>
    simp only [worst]
    exact max_le (a.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
      (b.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
  | toss w l r a b =>
    simp only [worst]
    exact (w.mono a b).trans (w.add _ _ _ _).le
  | raise _ a => simpa only [worst,one_mul] using a

theorem risk_mul {c : ℝ} (p : 0 ≤ c) (u : S → ℝ) (t : Tree S) :
    risk (fun s => c*u s) t = c*risk u t := by
  unfold risk
  induction t with
  | pay a => simp [worst]
  | next s => rfl
  | fork _ l r a b => rw [worst,worst,a,b,mul_max_of_nonneg _ _ p]
  | toss w l r a b => rw [worst,worst,a,b,Prob.mul]
  | raise _ a => simp only [worst,a,one_mul]

theorem risk_zero (t : Tree S) : risk (fun _ => 0) t = 0 := by
  simpa only [zero_mul] using risk_mul (le_refl 0) (fun _ => 1) t

theorem risk_pos (p : ∀ s, 0 ≤ u s) (t : Tree S) : 0 ≤ risk u t :=
  worst_pos zero_le_one (fun _ => le_rfl) p t

def survive (G : Game S) (n : ℕ) := (fun x s => risk x (G s))^[n] (fun _ => 1)
def waitCost (G : Game S) : ℕ → S → ℝ
| 0 => fun _ => 0
| n+1 => fun s => 1 + risk (waitCost G n) (G s)

theorem wait_pos (G : Game S) (n : ℕ) : ∀ s, 0 ≤ waitCost G n s := by
  induction n with
  | zero => exact fun _ => le_rfl
  | succ n ih => exact fun s => add_nonneg zero_le_one (risk_pos ih (G s))

theorem wait_step (G : Game S) (n : ℕ) :
    waitCost G (n+1) ≤ waitCost G n + survive G n := by
  induction n with
  | zero =>
    intro s
    simp [waitCost,risk_zero,survive]
  | succ n ih =>
    intro s
    have h := (worst_mono zero_le_one (fun _ => 0) ih (G s)).trans
      (risk_add (waitCost G n) (survive G n) (G s))
    change 1 + risk (waitCost G (n+1)) (G s) ≤
      1 + risk (waitCost G n) (G s) + survive G (n+1) s
    have eq : survive G (n+1) s = risk (survive G n) (G s) := by
      unfold survive
      rw [iterate_succ_apply']
    rw [eq,add_assoc]
    exact add_le_add_left h 1

structure Clock (G : Game S) where
  w : S → ℝ
  pos : ∀ s, 0 ≤ w s
  drift : ∀ s, 1+risk w (G s) ≤ w s

theorem Clock.one (c : Clock G) (s : S) : 1 ≤ c.w s :=
  (le_add_of_nonneg_right (risk_pos c.pos (G s))).trans (c.drift s)

theorem time (ok : Rules G) : Nonempty (Clock G) := by
  obtain ⟨n,r,h,lim⟩ := ok.stops
  have p : 0 < 1-r := sub_pos.mpr h
  let b := (1-r)⁻¹
  have bp : 0 < b := inv_pos.mpr p
  refine ⟨⟨fun s => b * waitCost G n s, fun s => mul_nonneg bp.le (wait_pos G n s),?_⟩⟩
  intro s
  have a : 1 + risk (waitCost G n) (G s) ≤ waitCost G n s + r :=
    (wait_step G n s).trans (add_le_add le_rfl (lim s))
  have e : b*(1-r) = 1 := inv_mul_cancel₀ p.ne'
  rw [risk_mul bp.le]
  change 1 + b * risk (waitCost G n) (G s) ≤ b * waitCost G n s
  rw [← e,← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [a]) bp.le

#print axioms time
end
end DoubleSix.Cash
