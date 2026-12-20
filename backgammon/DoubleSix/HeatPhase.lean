import DoubleSix.HeatTilt
import DoubleSix.HeatWindow

/-! Comparison with a moving phase. The target error is fixed over
the induction, so no accumulation or independence argument is needed. -/
namespace DoubleSix.Heat
open DoubleSix.Contest DoubleSix.Bell Real
noncomputable section

variable {σ b M A : ℝ} {h : 1 ≤ σ} {k n m : ℕ}

def TestPhase (k : ℕ) (h : 1 ≤ σ) (b M : ℝ) (n m : ℕ) :=
  shifted h (phase M (time n m)) n m ≤ F k n m + tolerance k b

theorem phase_step (law : Offset k h A) (pb : 1 ≤ b) (large : A*b^2 ≤ M)
    (pm : 0 < M) (dt : 2*(D k:ℝ) ≤ M) (mt : M ≤ time n m)
    (hn : D k < n) (hm : D k < m)
    (inside : |((n:ℝ)-m+phase M (time n m))/√(time n m)| ≤ b)
    (wins : ∀ j, 0 < j → j ≤ D k → TestPhase k h b M (n-j) m)
    (loss : ∀ j, 0 < j → j ≤ D k → TestPhase k h b M n (m-j)) :
    TestPhase k h b M n m := by
  let t := time n m
  let x := (n:ℝ)-m+phase M t
  unfold TestPhase
  rw [dynamic k hn hm]
  refine (law b M t x pb large (dt.trans mt) mt inside).trans (near ?_)
  intro p j hj dj
  obtain ⟨w,l,pt,g⟩ := step_time hn hm j hj dj
  have drift := phase_payment pm pt g
  cases p
  · have e := wins j hj dj
    change U h (x-M/t-j) (t-j) ≤ F k (n-j) m + _
    unfold TestPhase shifted at e
    rw [w,Nat.cast_sub (by omega : j ≤ n)] at e
    refine le_trans (down h (div_le_div_of_nonneg_right ?_ (sqrt_nonneg _))) e
    unfold x t
    linarith only [drift]
  have e := loss j hj dj
  change U h (x-M/t- -(j:ℝ)) (t-j) ≤ F k n (m-j) + _
  unfold TestPhase shifted at e
  rw [l,Nat.cast_sub (by omega : j ≤ m)] at e
  refine le_trans (down h (div_le_div_of_nonneg_right ?_ (sqrt_nonneg _))) e
  unfold x t
  linarith only [drift]

theorem phase_induction (law : Offset k h A) (high : σ ≤ D k)
    (pb : 1 ≤ b) (large : A*b^2 ≤ M) (wide : 4*b^2 ≤ M)
    (res : 2*(2*(D k:ℝ)+buffer k) ≤ M)
    (hn : 0 < n) (hm : 0 < m) (mt : M ≤ time n m) : TestPhase k h b M n m := by
  have pm : 0 < M := by nlinarith
  have dt : 2*(D k:ℝ) ≤ M := by
    linarith only [res,Nat.cast_nonneg (α:=ℝ) (D k),Nat.cast_nonneg (α:=ℝ) (buffer k)]
  have rm : (buffer k:ℝ) ≤ M := by
    linarith only [res,Nat.cast_nonneg (α:=ℝ) (D k),Nat.cast_nonneg (α:=ℝ) (buffer k)]
  suffices aux : ∀ s n m, n+m < s → 0 < n → 0 < m → M ≤ time n m →
      TestPhase k h b M n m from aux _ _ _ (Nat.lt_succ_self _) hn hm mt
  intro s
  induction s with
  | zero => intros; omega
  | succ s ih =>
    intro n m lt hn hm mt
    let y := ((n:ℝ)-m+phase M (time n m))/√(time n m)
    by_cases up : b ≤ y
    · exact (down h up).trans ((exterior h high (zero_le_one.trans pb)).trans
        (le_add_of_nonneg_left (interval k hn hm).1))
    have far_left (g : b*√(time n m) ≤ (m:ℝ)-n-buffer k) : TestPhase k h b M n m :=
      (one h y).trans (secure pb wide mt g hn hm)
    by_cases low : y ≤ -b
    · have z := (div_le_iff₀ (sqrt_pos.mpr (pm.trans_le mt))).mp low
      exact far_left (by linarith only [z,phase_base pm mt,pm,rm])
    have l := (lt_of_not_ge low).le
    by_cases ne : n ≤ D k
    · exact far_left (lead_window pb wide mt res n m (by exact_mod_cast ne) rfl)
    have nd := lt_of_not_ge ne
    have suffix : M + (D k:ℝ) < m := lt_of_not_ge fun e =>
      up (back_window pb wide mt (by linarith : (D k:ℝ) ≤ M) n m e rfl)
    have md : D k < m := by
      exact_mod_cast (show (D k:ℝ) < m by linarith)
    refine phase_step law pb large pm dt mt nd md (abs_le.mpr ⟨l,le_of_not_ge up⟩) ?_ ?_
    · intro j pj dj
      have w := (step_time nd md j pj dj).1
      refine ih _ _ (by omega) (by omega) hm ?_
      rw [w]
      have v : (j:ℝ) ≤ D k := by exact_mod_cast dj
      unfold time
      linarith only [v,suffix,Nat.cast_nonneg (α:=ℝ) n]
    intro j pj dj
    have w := (step_time nd md j pj dj).2.1
    refine ih _ _ (by omega) hn (by omega) ?_
    rw [w]
    have v : (j:ℝ) ≤ D k := by exact_mod_cast dj
    unfold time
    linarith only [v,suffix,Nat.cast_nonneg (α:=ℝ) n]

#print axioms phase_induction
end
end DoubleSix.Heat
