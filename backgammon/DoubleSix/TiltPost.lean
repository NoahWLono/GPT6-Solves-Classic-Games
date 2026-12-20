import DoubleSix.TiltGame

/-! At personal limit zero the tilted game has exactly the
post-Crawford offer rights. A linear price for all wins is enough
to compare the actual post-Crawford sequence to a biased race. -/
namespace DoubleSix.Tilt
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Contest
open DoubleSix.Series DoubleSix.Boundary DoubleSix.Coordinate
noncomputable section

def bias (r : ℝ) := r/(r+1)
variable {r : ℝ} {k : ℕ}

theorem bias_range (lo : 1 ≤ r) (hi : r ≤ 2) :
    0 ≤ bias r ∧ bias r ≤ 2/3 ∧ bias r ≤ 1 := by
  have h := zero_le_one.trans lo
  have d : 0 < r+1 := by linarith
  exact ⟨div_nonneg h d.le,(div_le_iff₀ d).mpr (by linarith),
    (div_le_iff₀ d).mpr (by linarith)⟩

theorem bias_pay (lo : 1 ≤ r) : bias r * (r+1) = r :=
  div_mul_cancel₀ _ (by linarith)

theorem bias_power (lo : 1 ≤ r) (hi : r ≤ 2) (j : ℕ) :
    (bias r)^j*(r+j) ≤ r := by
  obtain ⟨pos,_,cap⟩ := bias_range lo hi
  induction j with
  | zero => simp
  | succ i ih =>
    rw [pow_succ,mul_assoc,Nat.cast_succ]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg pos i)) ih
    linarith only [bias_pay lo,mul_le_of_le_one_left (Nat.cast_nonneg (α:=ℝ) i) cap]

theorem price_zero (lo : 1 ≤ r) :
    W 0 r+r ≤ H (fun j => r+j) := by
  let v : Reward := fun j => r+j
  have cmp : Compare (trial 1 0 r) (terms v) Eq (shift r) unit := by
    constructor
    · rintro c _ rfl
      refine ⟨?_,rfl⟩
      apply Bool.eq_false_iff.mpr
      intro h
      have no : amount c < 1 := ((offer _ _ _ _ _).mp h).2.2.resolve_left (by decide)
      exact not_lt_of_ge (stake_pos c) no
    · rintro c _ rfl p l
      change (shift r).eval (reward r p
        (Cube.stake (decode c)*Cube.factor l false (decode c))) ≤
        unit.eval (if p then 0 else v (points c l))
      rw [award_points,show Cube.stake (decode c) = stake c by
        rcases c with _|⟨i,p⟩
        · rfl
        obtain rfl : i = 0 := Fin.eq_zero _
        rfl,← points,shift_eval,identity]
      cases p
      · simp [reward,v,add_comm]
      have one : (1:ℝ) ≤ points c l := by exact_mod_cast (pts c l).1
      have pay := le_mul_of_one_le_right (zero_le_one.trans lo) one
      simp only [reward,if_true]
      linarith only [pay]
    rintro c _ rfl h
    have z := ((offer _ _ _ _ _).mp h).1
    obtain rfl : c = none := by
      rcases c with _|⟨i,p⟩
      · rfl
      simp [decode] at z
    refine Or.inr ⟨rfl,?_,rfl⟩
    change (shift r).eval (reward r false 1) ≤ unit.eval (v 1)
    simp [reward,v,add_comm]
  have f := cmp.opening (i:=-r) (j:=0) (by simp) rfl
  rwa [identity,shift_eval] at f

theorem bias_post (hk : 0 < k) (lo : 1 ≤ r) (hi : r ≤ 2)
    (good : 0 ≤ W 0 r) (n : ℕ) : bias r ^ n * r ≤ 6 * P k n := by
  obtain ⟨pos,small,cap⟩ := bias_range lo hi
  have s := Boundary.sequence hk
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases z : n=0
    · rw [z,s.base,pow_zero]
      linarith only [hi]
    have hn : 0 < n := Nat.pos_of_ne_zero z
    have m : r ≤ H (fun j => r+j) := (le_add_of_nonneg_left good).trans (price_zero lo)
    refine le_trans (mul_le_mul_of_nonneg_left m (pow_nonneg pos n)) ?_
    rw [← law.scale (pow_nonneg pos n),s.step hn,← law.scale (by norm_num : (0:ℝ) ≤ 6)]
    apply law.mono
    intro j hj
    change bias r ^ n * (r+j) ≤ 6 * P k (n-j)
    by_cases won : n ≤ j
    · rw [Nat.sub_eq_zero_of_le won,s.base]
      have up : bias r ^ n ≤ 2/3 := (pow_le_of_le_one pos cap z).trans small
      have cu : r+j ≤ 8 := by
        have e : (j:ℝ) ≤ 6 := by exact_mod_cast hj.2
        linarith
      linarith only [mul_le_mul up cu
        (add_nonneg (zero_le_one.trans lo) (Nat.cast_nonneg j)) (by norm_num)]
    have step := ih (n-j) (by have := hj.1; omega)
    have v := mul_le_mul_of_nonneg_left (bias_power lo hi j) (pow_nonneg pos (n-j))
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel (le_of_not_ge won)] at v
    exact v.trans step

theorem bias_edge (hk : 0 < k) (lo : 1 ≤ r) (hi : r ≤ 2)
    (good : 0 ≤ W 0 r) {n : ℕ} (hn : 0 < n) :
    bias r ^ n * r ≤ 12 * F k n 1 := by
  linarith only [bias_post hk lo hi good n,crawford_ge hk hn]

#print axioms price_zero
#print axioms bias_edge
end
end DoubleSix.Tilt
