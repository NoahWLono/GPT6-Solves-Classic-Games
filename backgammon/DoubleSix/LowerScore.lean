import DoubleSix.UpperScore

/-! A uniform increment at a subordinate score gives a truncated binomial
lower bound. This can be iterated at all lengths, including when neither
player's score remains fixed. -/
namespace DoubleSix.Strips

noncomputable def floorPrice (a : ℝ) : ℕ → ℕ → ℝ
| 0, _ => 1
| _+1, 0 => 1
| k+1, b+1 => floorPrice a k (b+1) + a * floorPrice a k b

variable {a : ℝ}

theorem initial (a : ℝ) (k) : floorPrice a k 0 = 1 := by cases k <;> rfl

theorem increment (a : ℝ) (k b : ℕ) :
    floorPrice a k (b+1) = floorPrice a k b + (k.choose (b+1):ℝ) * a^(b+1) := by
  induction k generalizing b with
  | zero => simp [floorPrice]
  | succ k ih =>
    rw [floorPrice.eq_3,ih b,Nat.choose_succ_succ',Nat.cast_add,add_mul]
    cases b with
    | zero =>
      rw [initial,initial,Nat.choose_zero_right,Nat.cast_one,one_mul,pow_one,mul_one]
      ac_rfl
    | succ b =>
      rw [floorPrice.eq_3]
      have eq : a * floorPrice a k (b+1) =
          a * floorPrice a k b + (k.choose (b+1):ℝ) * a^(b+1+1) := by
        rw [ih b,mul_add,mul_left_comm a,pow_succ' a (b+1)]
      rw [eq]
      ac_rfl

theorem floor_nonneg (ha : 0 ≤ a) (k b) : 0 ≤ floorPrice a k b := by
  induction b with
  | zero => rw [initial]; exact zero_le_one
  | succ b ih =>
    rw [increment]
    exact add_nonneg ih (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha _))

theorem floor_q (ha : 0 ≤ a) (k) {p q} (h : p ≤ q) :
    floorPrice a k p ≤ floorPrice a k q := by
  induction q,h using Nat.le_induction with
  | base => exact le_rfl
  | succ q _ ih =>
    rw [increment]
    exact ih.trans (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg ha _)))

theorem floor_n (ha : 0 ≤ a) (b) {p q} (h : p ≤ q) :
    floorPrice a p b ≤ floorPrice a q b := by
  induction q,h using Nat.le_induction with
  | base => exact le_rfl
  | succ q _ ih =>
    cases b with
    | zero => rw [initial,initial]
    | succ b => rw [floorPrice.eq_3]
                exact ih.trans (le_add_of_nonneg_right (mul_nonneg ha (floor_nonneg ha _ _)))

structure Minorant (X : Table) (g w : ℕ) (a l : ℝ) : Prop where
  positive : 0 ≤ a
  levelCost : 0 < g
  scoreCost : 0 < w
  floor : 0 ≤ l
  base : ∀ n m, 0 < m → l ≤ X n m
  step : ∀ n m, w ≤ n → g < m → ∀ c y : ℝ, 0 ≤ y → y ≤ c →
    (∀ j : ℕ, 0 < j → j ≤ w → c ≤ X (n-j) m) →
    (∀ j : ℕ, 0 < j → j ≤ g → y ≤ X n (m-j)) →
    c + a*y ≤ X n m

theorem Minorant.grow {X : Table} {g w l} (rule : Minorant X g w a l) (n m : ℕ) (hm : 0 < m) :
    l * floorPrice a (n/w) (level m g) ≤ X n m := by
  induction m using Nat.strong_induction_on generalizing n with
  | h m im =>
    induction n using Nat.strong_induction_on with
    | h n ino =>
      have p := rule.positive
      have g0 := rule.levelCost
      have w0 := rule.scoreCost
      by_cases b : m ≤ g
      · rw [level_small b,initial,mul_one]
        exact rule.base _ _ hm
      by_cases t : n < w
      · rw [Nat.div_eq_of_lt t,floorPrice,mul_one]
        exact rule.base _ _ hm
      let u := (n-w)/w
      let v := level (m-g) g
      have e : n/w = u+1 := by
        unfold u
        exact (congrArg (· / w) (Nat.sub_add_cancel (show w ≤ n by omega)).symm).trans
          (Nat.add_div_right _ w0)
      have f : level m g = v+1 := level_pred g0 (by omega)
      rw [e,f,floorPrice,mul_add,mul_left_comm l a]
      apply rule.step _ _ (by omega) (by omega)
      · exact mul_nonneg rule.floor (floor_nonneg p _ _)
      · exact mul_le_mul_of_nonneg_left (floor_q p _ (Nat.le_succ _)) rule.floor
      · intro j h hj
        refine le_trans ?_ (ino (n-j) (by omega))
        rw [f]
        exact mul_le_mul_of_nonneg_left
          (floor_n p _ (Nat.div_le_div_right (Nat.sub_le_sub_left hj _))) rule.floor
      intro j h hj
      refine le_trans ?_ (im (m-j) (by omega) n (by omega))
      apply mul_le_mul_of_nonneg_left _ rule.floor
      exact (floor_n p v (show u ≤ n/w by omega)).trans
        (floor_q p _ (level_mono (Nat.sub_le_sub_left hj _) _))

#print axioms increment
#print axioms Minorant.grow
end DoubleSix.Strips
