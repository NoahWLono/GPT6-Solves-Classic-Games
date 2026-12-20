import DoubleSix.HeatPhase

/-! A Gaussian sandwich with separate horizontal and vertical
errors, uniformly in both scores at each fixed cube cap. -/
namespace DoubleSix.Heat
open DoubleSix.Contest DoubleSix.Bell Real
noncomputable section

variable {σ b M A : ℝ} {h : 1 ≤ σ} {k n m : ℕ}

def Band (k : ℕ) (h : 1 ≤ σ) (A : ℝ) :=
  ∀ b : ℝ, 1 ≤ b → ∀ n m : ℕ, 0 < n → 0 < m → A*b^2 ≤ time n m →
    let t := time n m
    let a := phase (A*b^2) t
    U h ((n:ℝ)-m+a) t ≤ F k n m + tolerance k b ∧
    F k n m ≤ U h ((n:ℝ)-m-a) t + tolerance k b

theorem band (h : 1 ≤ σ) (high : σ ≤ D k) (good : ∃ δ, Stable k σ δ) :
    ∃ A : ℝ, 1 ≤ A ∧ Band k h A := by
  obtain ⟨δ,stable⟩ := good
  obtain ⟨u,pu,law⟩ := offset h stable
  let A := u+4+2*(2*(D k:ℝ)+buffer k)
  have dp := Nat.cast_nonneg (α:=ℝ) (D k)
  have bp := Nat.cast_nonneg (α:=ℝ) (buffer k)
  have pa : 1 ≤ A := by unfold A; linarith
  refine ⟨A,pa,?_⟩
  intro b pb n m hn hm mt t a
  have lower : A ≤ A*b^2 := le_mul_of_one_le_right (zero_le_one.trans pa) (by nlinarith)
  have wide : 4*b^2 ≤ A*b^2 :=
    mul_le_mul_of_nonneg_right (by unfold A; linarith) (sq_nonneg _)
  have res : 2*(2*(D k:ℝ)+buffer k) ≤ A*b^2 :=
    (show 2*(2*(D k:ℝ)+buffer k) ≤ A by unfold A; linarith).trans lower
  have large : u*b^2 ≤ A*b^2 :=
    mul_le_mul_of_nonneg_right (by unfold A; linarith) (sq_nonneg _)
  have l := phase_induction law high pb large wide res hn hm mt
  refine ⟨l,?_⟩
  have r : time m n = time n m := by unfold time; ring
  have q := phase_induction law high pb large wide res hm hn (mt.trans_eq r.symm)
  unfold TestPhase shifted at q
  rw [r,show (m:ℝ)-n+phase (A*b^2) (time n m) = -((n:ℝ)-m-a) by unfold a t; ring] at q
  change U h (-((n:ℝ)-m-a)) t ≤ _ at q
  unfold U at q ⊢
  rw [neg_div] at q
  linarith only [q,Bell.flip h (((n:ℝ)-m-a)/√t),Contest.flip k hn hm]

theorem one_direction (law : Band k h A) (pa : 1 ≤ A) (pb : 1 ≤ b)
    (hn : 0 < n) (hm : 0 < m) (mt : A*b^2 ≤ time n m) :
    shifted h 0 n m ≤ F k n m + tolerance k b +
      coef h * (A*b^2*(4+log (time n m))) / √(time n m) := by
  let x := (n:ℝ)-m
  let t := time n m
  let a := phase (A*b^2) t
  have pm : 1 ≤ A*b^2 := one_le_mul_of_one_le_of_one_le pa (by nlinarith)
  have p : 0 ≤ a := (show 0 ≤ 4*(A*b^2) by linarith only [pm]).trans
    (phase_base (zero_lt_one.trans_le pm) mt)
  have e := lip h (div_le_div_of_nonneg_right
    (show x+0 ≤ x+a by linarith) (sqrt_nonneg t))
  rw [← sub_div,show x+a-(x+0) = a by ring,← mul_div_assoc] at e
  refine e.trans (add_le_add (law b pb n m hn hm mt).1 ?_)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (upper_phase pm mt) (coef_pos h).le) (sqrt_nonneg _)

theorem unshifted (law : Band k h A) (pa : 1 ≤ A) (pb : 1 ≤ b)
    (hn : 0 < n) (hm : 0 < m) (mt : A*b^2 ≤ time n m) :
    |F k n m - shifted h 0 n m| ≤ tolerance k b +
      coef h * (A*b^2*(4+log (time n m))) / √(time n m) := by
  have r : time m n = time n m := by unfold time; ring
  have e := one_direction law pa pb hm hn (mt.trans_eq r.symm)
  rw [r] at e
  rw [abs_le]
  constructor
  · linarith only [one_direction law pa pb hn hm mt]
  linarith only [e,symmetric h n m,Contest.flip k hn hm]

#print axioms band
#print axioms unshifted
end
end DoubleSix.Heat
