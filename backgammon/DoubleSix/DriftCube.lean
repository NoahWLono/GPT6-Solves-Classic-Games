import DoubleSix.DriftRoll
import DoubleSix.Guard

/-! A weighted contraction test for both owned cube rights on a narrow
interval. In roller signs the probe lies *below* the interval on each
side. It need not be a valid equity vector. -/
namespace DoubleSix.Drift
open DoubleSix.Segment DoubleSix.Full DoubleSix.Unlimited
noncomputable section

def Inside (k : ℕ) (l u x : Node → ℝ) : Prop :=
  ∀ s, activeRow k s → l s ≤ price x s ∧ price x s ≤ u s

structure Checks (k : ℕ) (j : Bool) (l u h z : Node → ℝ) (K : ℝ) : Prop where
  pos : 0 < K
  weight : ∀ s, activeRow k s → 1 ≤ h s
  narrow : ∀ s, activeRow k s → K*(u s-l s) ≤ 1
  probe : ∀ s, activeRow k s → h s ≤ K*(l s-price z s)
  slack : ∀ s, activeRow k s → K*(price (R j z) s-l s) ≤ h s-1
  option : ∀ s, activeRow k s → mayOffer s →
    1 ≤ 2*l (afterTake s) ∨ 2*u (afterTake s) ≤ l s ∨
      2*(h (afterTake s)-1) ≤ h s-1

variable {k : ℕ} {j : Bool} {s : Node} {l u x y z h : Node → ℝ} {K d : ℝ}

theorem roller (j : Bool) (x : Node → ℝ) (s : Node) :
    price (F j x) s =
      if mayOffer s then max (price (R j x) s) (min 1 (2*price (F j x) (afterTake s)))
      else price (R j x) s := by
  have a : ¬mayOffer (afterTake s) := by
    simp [mayOffer,afterTake]
  simp only [price,F,if_neg a]
  by_cases t : mayOffer s
  · simp only [t,if_true,afterTake,see]
    split
    · simp only [max_def,min_def]; split_ifs <;> linarith
    · rfl
  · simp only [if_neg t]

theorem roll_le (j : Bool) (x : Node → ℝ) (s : Node) :
    price (R j x) s ≤ price (F j x) s := by
  rw [roller]; split
  · exact le_max_left _ _
  · exact le_rfl

theorem other (j : Bool) (x : Node → ℝ) (s : Node) :
    price (F j x) (afterTake s) = price (R j x) (afterTake s) := by
  rw [roller]
  apply if_neg
  simp [mayOffer,afterTake]

theorem abs_price (s : Node) (x y : Node → ℝ) :
    |price x s-price y s| = |x s-y s| := by
  unfold price see
  split
  · rw [show -x s - -y s = y s - x s by ring, abs_sub_comm]
  · rfl

theorem Near.symm (a : Near k h x y d) : Near k h y x d := by
  intro s b
  rw [abs_sub_comm]
  exact a s b

variable (c : Checks k j l u h z K)
include c

theorem narrowDist (a : Inside k l u x) (b : Inside k l u y) :
    Near k h x y (1/K) := by
  intro s v
  rw [← abs_price,mul_one_div,le_div_iff₀ c.pos,mul_comm]
  have r : |price x s-price y s| ≤ u s-l s := by
    obtain ⟨p,q⟩ := a s v
    obtain ⟨f,g⟩ := b s v
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  exact (mul_le_mul_of_nonneg_left r c.pos.le).trans ((c.narrow s v).trans (c.weight s v))

theorem oriented (a : Inside k l u x) (ax : Inside k l u (F j x))
    (byy : Inside k l u (F j y)) (d0 : 0 ≤ d) (d1 : d*K ≤ 1)
    (dist : Near k h x y d) (s : Node) (v : activeRow k s) :
    price (F j y) s ≤ price (F j x) s+(h s-1)*d := by
  have pr : Probe k h x z K := by
    intro i t
    exact (c.probe i t).trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (a i t).1 _) c.pos.le)
  have nonneg := mul_nonneg d0 c.pos.le
  have roll (i : Node) (t : activeRow k i) :
      price (R j y) i ≤ price (F j x) i+(h i-1)*d := by
    apply (compareRoll j t dist pr d0 nonneg d1).trans
    apply (mix_mono nonneg d1 (roll_le j x i) (le_refl _)).trans
    have q := (mul_le_mul_of_nonneg_left (sub_le_sub_left (ax i t).1
      (price (R j z) i)) c.pos.le).trans (c.slack i t)
    unfold mix
    linarith only [mul_le_mul_of_nonneg_right q d0]
  rw [roller j y]
  split
  next ok =>
    refine max_le (roll s v) ?_
    let t := afterTake s
    have valid : activeRow k t := ⟨v.1,by simp [t,afterTake]⟩
    have offer : min 1 (2*price (F j x) t) ≤ price (F j x) s := by
      rw [roller j x s,if_pos ok]
      exact le_max_right _ _
    have gain := mul_nonneg (sub_nonneg.mpr (c.weight s v)) d0
    rcases c.option s v ok with p|q|w
    · have eq : min 1 (2*price (F j x) t) = 1 :=
        min_eq_left (p.trans (mul_le_mul_of_nonneg_left (ax t valid).1 (by norm_num)))
      rw [eq] at offer
      exact (min_le_left _ _).trans (offer.trans (le_add_of_nonneg_right gain))
    · exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left (byy t valid).2
        (by norm_num : (0:ℝ) ≤ 2)).trans (q.trans ((ax s v).1.trans (le_add_of_nonneg_right gain))))
    · have r := roll t valid
      rw [← other] at r
      rcases le_total 1 (2*price (F j x) t) with high|low
      · rw [min_eq_left high] at offer
        exact (min_le_left _ _).trans (offer.trans (le_add_of_nonneg_right gain))
      rw [min_eq_right low] at offer
      apply (min_le_right _ _).trans
      change 2*price (F j y) t ≤ _
      change 2*(h t-1) ≤ _ at w
      linarith only [offer,r,mul_le_mul_of_nonneg_right w d0]
  next => exact roll s v

theorem shrink (a : Inside k l u x) (b : Inside k l u y)
    (ax : Inside k l u (F j x)) (byy : Inside k l u (F j y))
    (d0 : 0 ≤ d) (dist : Near k h x y d) (s : Node) (v : activeRow k s) :
    |F j x s-F j y s| ≤ (h s-1)*d := by
  let e := min d (1/K)
  have e0 : 0 ≤ e := le_min d0 (div_nonneg zero_le_one c.pos.le)
  have e1 : e*K ≤ 1 := (le_div_iff₀ c.pos).mp (min_le_right _ _)
  have bd : Near k h x y e := by
    intro i t
    unfold e
    rcases le_total d (1/K) with a1|a2
    · rw [min_eq_left a1];exact dist i t
    · rw [min_eq_right a2];exact narrowDist c a b i t
  rw [← abs_price]
  apply le_trans _ (mul_le_mul_of_nonneg_left (min_le_left d (1/K))
    (sub_nonneg.mpr (c.weight s v)))
  exact abs_le.mpr ⟨by linarith only [oriented c a ax byy e0 e1 bd s v],
    by linarith only [oriented c b byy ax e0 e1 bd.symm s v]⟩

#print axioms shrink
end
end DoubleSix.Drift
