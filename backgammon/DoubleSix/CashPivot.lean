import DoubleSix.CashRaw

/-! Scalar elimination for a monotone affine map bracketed by a strict
lower vector and a fixed point. The strict inequality certifies every
pivot, in any order. -/
namespace DoubleSix.Cash.Pivot
open Function
variable {S : Type} [DecidableEq S]

abbrev Operator (S K : Type) := (S → K) → S → K

def unit {K : Type} [Zero K] [One K] (j : S) : S → K := update 0 j 1

noncomputable section
variable (T : Operator S ℝ) (k : S)

def col (j : S) : S → ℝ := T (unit j) - T 0

def LinearIn : Prop :=
  ∀ (x : S → ℝ) (j s : S) (z : ℝ),
    T (update x j z) s = T x s + (z-x j) * col T j s

structure Bracket (v a : S → ℝ) : Prop where
  mono : Monotone T
  lin : LinearIn T
  fixed : T a = a
  order : v ≤ a
  lift : ∀ s, v s < T v s

def denom := 1 - col T k k
def plug (x : S → ℝ) := update x k (T (update x k 0) k / denom T k)

def reduce (x : S → ℝ) (s : S) :=
  T x s + (T x k - x k) / denom T k * col T k s

variable {T} {v a : S → ℝ}

theorem set_le {x y : S → ℝ} {z t : ℝ}
    (h : x ≤ y) (g : z ≤ t) : update x k z ≤ update y k t := by
  intro s
  by_cases e : s=k
  · rw [e,update_self,update_self]; exact g
  simpa only [update_of_ne e] using h s

theorem col_pos (m : Monotone T) : 0 ≤ col T k := by
  intro s
  change 0 ≤ T (unit k) s - T 0 s
  refine sub_nonneg.mpr (m ?_ s)
  intro j
  change (0:ℝ) ≤ update (0:S → ℝ) k (1:ℝ) j
  by_cases e : j=k
  · rw [e,update_self]; exact zero_le_one
  rw [update_of_ne e]; exact le_rfl

namespace Bracket
variable (h : Bracket T v a)
include h

theorem positive : 0 < denom T k := by
  have le : update v k (a k) ≤ a := by
    have p := set_le k h.order (show a k ≤ a k from le_rfl)
    rwa [update_eq_self] at p
  have c := h.mono le k
  rw [h.lin,h.fixed] at c
  have u : 0 < a k - v k := sub_pos.mpr
    ((h.lift k).trans_le ((h.mono h.order k).trans_eq (congrFun h.fixed k)))
  have t : 0 < (a k-v k)*denom T k := by unfold denom; nlinarith only [h.lift k,c]
  exact pos_of_mul_pos_right t u.le

theorem equation : reduce T k = T ∘ plug T k := by
  funext x s
  rw [comp_apply,plug,h.lin,h.lin,reduce]
  have p := (h.positive k).ne'
  have e : (T x k+(0-x k)*col T k k) / denom T k-x k =
      (T x k-x k)/denom T k := by
    field_simp
    unfold denom
    ring
  rw [e]

theorem grows : Monotone (reduce T k) := by
  rw [h.equation k]
  intro x y xy
  apply h.mono
  exact set_le k xy (div_le_div_of_nonneg_right (h.mono (set_le k xy le_rfl) k)
    (h.positive k).le)

theorem lifts (s : S) : v s < reduce T k v s := by
  exact (h.lift s).trans_le (le_add_of_nonneg_right
    (mul_nonneg (div_nonneg (sub_nonneg.mpr (h.lift k).le) (h.positive k).le)
      (col_pos k h.mono s)))

end Bracket
theorem unchanged (fix : T a = a) : reduce T k a = a := by
  funext s
  simp [reduce,fix]

#print axioms Bracket.positive
#print axioms Bracket.equation
end
end DoubleSix.Cash.Pivot
