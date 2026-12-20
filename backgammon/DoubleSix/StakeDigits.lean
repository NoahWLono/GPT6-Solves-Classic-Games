import DoubleSix.StakePlan

/-! Direct integer checks for a pair of geometric probabilities. A
certificate lists a take weight and an available bound after each offer.
The powers can have different bases and all rounding is in the proposal. -/
namespace DoubleSix.Stakes.Digits

noncomputable def win (A j : ℕ) : ℝ := (((A:ℝ)+1)/A)^j
noncomputable def loss (B j : ℕ) : ℝ := ((B:ℝ)/(B+1))^j

def clears (A B x y j k z : ℕ) : Bool :=
  decide (x*(A+1)^j*(B+1)^k + A^j*(y*B^k) ≤ z*A^j*(B+1)^k)

def tests (A B x y s r z : ℕ) : Bool :=
  [1,2,3].all fun f =>
    clears A B x y (s*f) (r*f) z && clears A B y x (r*f) (s*f) z

def enough (A B x y s z : ℕ) : Bool :=
  [1,2,3].all fun f =>
    clears A B x 0 (s*f) 0 z && clears A B y 0 (2*s*f) 0 z

def audit (A B s x y z : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (t,w)::tail =>
    tests A B x y s s z && decide (t ≤ y) && clears A B (y-t) w s 0 z &&
    if tail.isEmpty then decide (1 < s) && tests A B x t s (2*s) w
    else (decide (s ≤ 1) || enough A B x y s z) && audit A B (2*s) t x w tail

variable {A B x y j k z s r : ℕ}

theorem clear (ha : 0 < A) (h : clears A B x y j k z) :
    x*win A j + y*loss B k ≤ z := by
  simp only [clears,decide_eq_true_eq] at h
  have a : 0 < (A:ℝ)^j := pow_pos (Nat.cast_pos.mpr ha) _
  have b : 0 < ((B:ℝ)+1)^k := pow_pos (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one) _
  rw [win,loss,div_pow,div_pow,← mul_div_assoc,← mul_div_assoc,div_add_div _ _ a.ne' b.ne',
      div_le_iff₀ (mul_pos a b),← mul_assoc (z:ℝ)]
  exact_mod_cast h

theorem check (ha : 0 < A) (h : tests A B x y s r z) :
    Range (win A) (loss B) s r x y z := by
  simp only [tests,List.all_eq_true,Bool.and_eq_true] at h
  refine ⟨Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _,?_⟩
  intro f lo hi
  obtain ⟨a,b⟩ := h f (by simp; omega)
  refine ⟨clear ha a,?_⟩
  rw [add_comm]
  exact clear ha b

theorem sufficient (ha : 0 < A) (h : enough A B x y s z) :
    Range (win A) (fun _ => 0) s (2*s) x y z := by
  simp only [enough,List.all_eq_true,Bool.and_eq_true] at h
  refine ⟨Nat.cast_nonneg _,Nat.cast_nonneg _,Nat.cast_nonneg _,?_⟩
  intro f lo hi
  obtain ⟨a,b⟩ := h f (by simp; omega)
  constructor
  · simpa using clear ha a
  simpa using clear ha b

theorem sound {l : List (ℕ × ℕ)} (ha : 0 < A) (hs : 0 < s) (h : audit A B s x y z l) :
    Plan (win A) (loss B) s x y z := by
  induction l generalizing s x y z with
  | nil => simp [audit] at h
  | cons head tail rec =>
    obtain ⟨t,w⟩ := head
    rw [audit,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨a,b⟩,c⟩,rest⟩ := h
    have sh : (t:ℝ) ≤ y := by exact_mod_cast b
    have price := clear ha c
    rw [loss,pow_zero,mul_one,Nat.cast_sub b] at price
    have inc : (1:ℝ)*w ≤ z-((y:ℝ)-t)*win A s := by linarith only [price]
    have keep (f : Curve) (j : ℕ) (_ : 0 < j) : f j ≤ 1*f j := by simp
    by_cases u : tail.isEmpty = true
    · rw [if_pos u,Bool.and_eq_true,decide_eq_true_eq] at rest
      exact Plan.stop rest.1 (check ha a) sh
        ((check ha rest.2).scale hs (by omega) zero_le_one (keep _) (keep _) inc)
    rw [if_neg u,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at rest
    refine Plan.rise (check ha a) sh (fun g => sufficient (B:=B) ha
      (rest.1.resolve_left (by omega))) ?_
    exact (rec (by omega) rest.2).scale (by omega) zero_le_one (keep _) (keep _) inc


theorem divide_range {g l : Curve} {x y z w : ℝ} (pos : 0 < w)
    (h : Range g l s r x y z) : Range g l s r (x/w) (y/w) (z/w) := by
  refine ⟨div_nonneg h.left pos.le,div_nonneg h.right pos.le,div_nonneg h.bound pos.le,?_⟩
  intro f lo hi
  obtain ⟨a,b⟩ := h.points f lo hi
  constructor <;> rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div]
  · exact div_le_div_of_nonneg_right a pos.le
  exact div_le_div_of_nonneg_right b pos.le

theorem divide_plan {g l : Curve} {x y z w : ℝ} (pos : 0 < w)
    (h : Plan g l s x y z) : Plan g l s (x/w) (y/w) (z/w) := by
  induction h with
  | rise now share dead paid ih =>
    refine Plan.rise (divide_range pos now) (div_le_div_of_nonneg_right share pos.le)
      (fun a => divide_range pos (dead a)) ?_
    rw [← sub_div,div_mul_eq_mul_div,← sub_div]
    exact ih
  | stop live now share paid =>
    refine Plan.stop live (divide_range pos now) (div_le_div_of_nonneg_right share pos.le) ?_
    rw [← sub_div,div_mul_eq_mul_div,← sub_div]
    exact divide_range pos paid

def verified (A B w : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  decide (0<A ∧ 0<B ∧ 0<w ∧ (A+1)^6 ≤ 2*A^6) && audit A B 1 w w (2*w) l

def Result (A B : ℕ) : Prop :=
  1 < ((A:ℝ)+1)/A ∧ 0 < (B:ℝ)/(B+1) ∧ (B:ℝ)/(B+1) ≤ 1 ∧
    win A 6 ≤ 2 ∧ Plan (win A) (loss B) 1 1 1 2

theorem certified {w : ℕ} {l : List (ℕ × ℕ)} (h : verified A B w l) :
    Result A B := by
  simp only [verified,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨ha,hb,hw,short⟩,p⟩ := h
  have a : 0 < (A:ℝ) := by exact_mod_cast ha
  have b : 0 < (B:ℝ) := by exact_mod_cast hb
  have c : 0 < (w:ℝ) := by exact_mod_cast hw
  have u := add_pos b zero_lt_one
  refine ⟨(lt_div_iff₀ a).mpr (by linarith),div_pos b u,
    (div_le_iff₀ u).mpr (by linarith),?_,?_⟩
  · rw [win,div_pow,div_le_iff₀ (pow_pos a _)]
    exact_mod_cast short
  have plan := sound ha Nat.one_pos p
  rw [Nat.cast_mul,Nat.cast_ofNat] at plan
  simpa only [div_self c.ne',mul_div_cancel_right₀ _ c.ne'] using divide_plan c plan

#print axioms sound
#print axioms certified
end DoubleSix.Stakes.Digits
