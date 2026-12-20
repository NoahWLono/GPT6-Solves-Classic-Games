import DoubleSix.CashPivot

/-! Pivoting preserves coordinate affinity, positivity of the strict
comparison and all already eliminated coordinate independences. -/
namespace DoubleSix.Cash.Pivot
open Function
noncomputable section
variable {S : Type} [DecidableEq S]
variable {T : Operator S ℝ} {v a : S → ℝ}

def projected (T : Operator S ℝ) (k j s : S) :=
  col T j s + (col T j k - (if k=j then 1 else 0)) / denom T k * col T k s

theorem update_point (x : S → ℝ) (k j : S) (z : ℝ) :
    update x j z k = x k + (z-x j) * (if k=j then 1 else 0) := by
  by_cases h : k=j
  · rw [if_pos h,h,update_self];ring
  rw [if_neg h,update_of_ne h];ring

theorem shift (lin : LinearIn T) (k : S) (x : S → ℝ) (j s : S) (z : ℝ) :
    reduce T k (update x j z) s =
    reduce T k x s + (z-x j)*projected T k j s := by
  rw [reduce,reduce,lin x j s z,lin x j k z,update_point,projected]
  ring

theorem column (lin : LinearIn T) (k j s : S) :
    col (reduce T k) j s = projected T k j s := by
  change reduce T k (update 0 j 1) s - reduce T k 0 s = _
  rw [shift lin]
  simp

theorem affine (lin : LinearIn T) (k : S) : LinearIn (reduce T k) := by
  intro x j s z
  rw [shift lin,column lin]

theorem Bracket.remains (h : Bracket T v a) (k : S) : Bracket (reduce T k) v a :=
  ⟨h.grows k,affine h.lin k,unchanged k h.fixed,h.order,h.lifts k⟩

def ignores (T : Operator S ℝ) (j : S) := ∀ x z, T (update x j z) = T x

theorem ignores_next {j : S} (r : ignores T j) (k : S) (h : Bracket T v a) :
    ignores (reduce T k) j := by
  intro x z
  by_cases e : j=k
  · rw [e,h.equation k,comp_apply,comp_apply,plug,plug,update_idem,update_idem]
  funext s
  rw [reduce,reduce,r x z,update_of_ne (Ne.symm e)]

theorem ignores_self (h : Bracket T v a) (k : S) : ignores (reduce T k) k := by
  intro x z
  rw [h.equation k,comp_apply,comp_apply,plug,plug,update_idem,update_idem]

def eliminate (T : Operator S ℝ) (l : List S) := l.foldl reduce T

theorem forgets (h : Bracket T v a) (l : List S) (j : S)
    (e : j ∈ l ∨ ignores T j) : ignores (eliminate T l) j := by
  induction l generalizing T with
  | nil => exact e.resolve_left (by simp)
  | cons k l ih =>
    apply ih (h.remains k)
    rcases e with p|p
    · rcases List.mem_cons.mp p with u|u
      · subst j;exact .inr (ignores_self h k)
      exact .inl u
    exact .inr (ignores_next p k h)

theorem persists (p : T a = a) (l : List S) : eliminate T l a = a := by
  induction l generalizing T with
  | nil => exact p
  | cons k l ih => exact ih (unchanged k p)

theorem constant (h : ∀ j, ignores T j) (l : List S) (x y : S → ℝ)
    (e : ∀ j, j ∉ l → x j = y j) : T x = T y := by
  induction l generalizing x with
  | nil => rw [funext fun j => e j (by simp)]
  | cons k l ih =>
    rw [← h k x (y k)]
    apply ih
    intro j hj
    by_cases p : j=k
    · rw [p,update_self]
    rw [update_of_ne p]
    exact e j (by simp [p,hj])

theorem recover (h : Bracket T v a) (l : List S) (all : ∀ j, j ∈ l)
    {b : S → ℝ} (p : T b = b) : eliminate T l 0 = b := by
  have ig (j : S) := forgets h l j (.inl (all j))
  exact (constant ig l 0 b (fun j e => (e (all j)).elim)).trans (persists p l)

theorem Bracket.unique (h : Bracket T v a) (l : List S) (all : ∀ j, j ∈ l)
    {b : S → ℝ} (p : T b = b) : a = b :=
  (recover h l all h.fixed).symm.trans (recover h l all p)

#print axioms recover
#print axioms Bracket.unique
end
end DoubleSix.Cash.Pivot
