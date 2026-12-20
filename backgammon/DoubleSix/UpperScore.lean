import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Choose.Basic

/-! Pascal majorant for any continuation game where a lost board with
an undoubled leader costs at least g points. The upper comparison
lets the opponent decline all voluntary cube opportunities. -/
namespace DoubleSix.Strips

def level (m g : ℕ) := (m-1)/g
noncomputable def upper (n q : ℕ) : ℝ := (Nat.choose (n+q) q : ℝ)

theorem nonneg (n q : ℕ) : 0 ≤ upper n q := Nat.cast_nonneg _

theorem up_n {a b} (h : a ≤ b) (q : ℕ) : upper a q ≤ upper b q :=
  Nat.cast_le.mpr (Nat.choose_le_choose _ (Nat.add_le_add_right h _))

theorem exchange (n q : ℕ) : upper n q = upper q n := by
  unfold upper
  rw [Nat.add_comm n q,← Nat.choose_symm (Nat.le_add_right q n)]
  rw [Nat.add_sub_cancel_left]

theorem up_q (n) {a b : ℕ} (h : a ≤ b) : upper n a ≤ upper n b := by
  rw [exchange,exchange n b]
  exact up_n h _

theorem pascal (n q : ℕ) :
    upper (n+1) (q+1) = upper n (q+1) + upper (n+1) q := by
  unfold upper
  rw [show n+1+(q+1) = n+(q+1)+1 by omega,Nat.choose_succ_succ',
    show n+1+q=n+(q+1) by omega,Nat.cast_add,add_comm]

theorem level_small {m g} (h : m ≤ g) : level m g = 0 := by
  unfold level
  by_cases a : g = 0
  · simp [a]
  exact Nat.div_eq_of_lt (by omega)

theorem level_pred {m g} (p : 0 < g) (h : g < m) :
    level m g = level (m-g) g + 1 := by
  unfold level
  rw [show m-1 = (m-g-1)+g by omega,Nat.add_div_right _ p]

theorem level_mono {a b} (h : a ≤ b) (g) : level a g ≤ level b g :=
  Nat.div_le_div_right (Nat.sub_le_sub_right h 1)

abbrev Table := ℕ → ℕ → ℝ

/-- Both variables are points still required. The first side's score
can saturate at zero, at which its value is one. The second stays live. -/
structure Majorant (P : ℕ → ℝ) (U : Table) (g : ℕ) : Prop where
  weight : ∀ n, 0 ≤ P n
  gap : 0 < g
  small : ∀ n m, 0 < m → m ≤ g → U n m ≤ P n
  won : ∀ m, 0 < m → U 0 m ≤ P 0
  edge : ∀ m, g < m → U 1 m ≤ 2*P 1
  advance : ∀ n m, 1 < n → g < m → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
    (∀ j : ℕ, 0 < j → U (n-j) m ≤ a * P (n-j)) →
    (∀ j : ℕ, g ≤ j → j < m → U n (m-j) ≤ b * P n) →
    U n m ≤ (a+b)*P n

theorem Majorant.choose {P U g} (rule : Majorant P U g) (n m : ℕ) (hm : 0 < m) :
    U n m ≤ upper n (level m g) * P n := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m im =>
    by_cases a : m ≤ g
    · rw [level_small a,upper,Nat.choose_zero_right,Nat.cast_one,one_mul]
      exact rule.small n m hm a
    have pos := rule.gap
    have gt : g < m := by omega
    have smaller := level_pred pos gt
    induction n using Nat.strong_induction_on with
    | h n inow =>
      cases n with
      | zero =>
        rw [exchange,upper,Nat.choose_zero_right,Nat.cast_one,one_mul]
        exact rule.won m hm
      | succ k =>
        by_cases b : k = 0
        · subst k
          refine (rule.edge m gt).trans (mul_le_mul_of_nonneg_right ?_ (rule.weight 1))
          have two : (2:ℝ) = upper 1 1 := by
            unfold upper
            rw [Nat.choose_one_right,Nat.cast_add,Nat.cast_one,one_add_one_eq_two]
          rw [two]
          exact up_q _ (by omega)
        have eq : upper (k+1) (level m g) = upper k (level m g) + upper (k+1) (level (m-g) g) :=
          by rw [smaller,pascal]
        rw [eq]
        apply rule.advance _ _ (by omega) gt _ _ (nonneg _ _) (nonneg _ _)
        · intro j hj
          exact (inow (k+1-j) (by omega)).trans
            (mul_le_mul_of_nonneg_right (up_n (by omega) _) (rule.weight _))
        intro j hj h
        exact (im (m-j) (by omega) (k+1) (by omega)).trans
          (mul_le_mul_of_nonneg_right (up_q _ (level_mono (by omega) _)) (rule.weight _))

#print axioms Majorant.choose
end DoubleSix.Strips
