import DoubleSix.Stationary

/-! Extending a fixed six-term linear recurrence to later layers with
different lags. The additional comparison tests need not involve the
opening awards directly. Individual values may have signed weights. -/
namespace DoubleSix.Series

def Follows (h : Reward) (N : ℕ) (x : ℕ → ℝ) : Prop :=
  ∀ n, N ≤ n → x n = dot h (window x n)

variable {N K : ℕ} {h x y : Reward}

theorem Follows.lag (fx : Follows h N x) (j : ℕ) (later : N+j ≤ K) :
    Follows h K (fun n => x (n-j)) := by
  intro i hi
  dsimp only
  rw [fx (i-j) (by omega)]
  apply dot_ext
  intro k _
  simp only [window,Nat.sub_sub,Nat.add_comm j k]

theorem Follows.add (fx : Follows h N x) (fy : Follows h N y) :
    Follows h N (fun n => x n + y n) := by
  intro i hi
  dsimp only
  rw [fx i hi,fy i hi,← dot_add]
  rfl

theorem Follows.scale (fx : Follows h N x) (a : ℝ) :
    Follows h N (fun n => a*x n) := by
  intro i hi
  dsimp only
  rw [fx i hi,← dot_mul]
  rfl

theorem Follows.dominates (fx : Follows h N x) (fy : Follows h N y)
    (hh : ∀ j, Award j → 0 ≤ h j) (hr : N ≤ K+6)
    (seed : ∀ i, K ≤ i → i < K+6 → x i ≤ y i) :
    ∀ i, K ≤ i → x i ≤ y i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    intro hi
    by_cases g : i < K+6
    · exact seed i hi g
    rw [fx i (by omega),fy i (by omega)]
    have step (j) (a : Award j) : h j * window x i j ≤ h j * window y i j := by
      apply mul_le_mul_of_nonneg_left _ (hh j a)
      unfold Award at a
      exact ih (i-j) (by omega) (by omega)
    unfold dot
    repeat' first | apply add_le_add | exact step _ ⟨by decide,by decide⟩

#print axioms Follows.dominates
end DoubleSix.Series
