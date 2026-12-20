import DoubleSix.ElimStep

/-! A constructive optimizer for one coordinate subject to a
piecewise-affine inequality in a finite box. First project the
auxiliary coordinates, then reconstruct an optimal rational table.
An unsuccessful result is detected by checking the returned table. -/
namespace DoubleSix.Eliminate
open DoubleSix.Piecewise Function

variable {S : Type} [DecidableEq S]

def maximize (i : S) : List S → Expr S → S → ℚ
| [], a =>
  let z := fun _ => (0:ℚ)
  update z i (selected z i a)
| k::ks, a =>
  let y := maximize i ks (remove k a)
  update y k (selected y k a)

def feasible (a : Expr S) (x : S → ℝ) : Prop :=
  value x a ≤ 0 ∧ ∀ k, bounded (x k)

theorem raised {a : Expr S} {y : S → ℚ} {k : S} {t : ℝ}
    (ok : bounded t) (le : value (update (Piecewise.cast y) k t) a ≤ 0)
    (bd : ∀ s, bounded (Piecewise.cast y s)) :
    feasible a (Piecewise.cast (update y k (selected y k a))) := by
  obtain ⟨_,bt,v⟩ := select_ok y k a le ok
  refine ⟨v,?_⟩
  rw [exact_write]
  intro s
  by_cases h : s=k
  · rw [h,update_self]
    exact bt
  rw [update_of_ne h]
  exact bd _

theorem optimize (i : S) (ks : List S) (a : Expr S) (x : S → ℝ) (free : i ∉ ks)
    (rest : ∀ s, s ≠ i → s ∉ ks → x s=0) (works : feasible a x) :
    feasible a (Piecewise.cast (maximize i ks a)) ∧
      x i ≤ Piecewise.cast (maximize i ks a) i := by
  induction ks generalizing x a with
  | nil =>
    let y := fun _ : S => (0:ℚ)
    have eq : update (Piecewise.cast y) i (x i) = x := by
      funext s
      by_cases h : s=i
      · rw [h,update_self]
      rw [update_of_ne h,rest s h (by simp)]
      simp [Piecewise.cast,y]
    have le : value (update (Piecewise.cast y) i (x i)) a ≤ 0 := eq.symm ▸ works.1
    have bd : ∀ s, bounded (Piecewise.cast y s) := by intro; norm_num [Piecewise.cast,y,bounded]
    rw [maximize]
    refine ⟨raised (works.2 i) le bd,?_⟩
    rw [exact_write,update_self]
    exact (select_ok y i a le (works.2 i)).1
  | cons k ks ih =>
    simp only [List.mem_cons,not_or] at free
    let v := update x k 0
    have r : ∀ s, s ≠ i → s ∉ ks → v s=0 := by
      intro s ne no
      by_cases e : s=k
      · rw [e]; exact update_self _ _ _
      exact (update_of_ne e _ _).trans (rest _ ne (by simp [e,no]))
    have g : feasible (remove k a) v := by
      constructor
      · apply (remove_iff v k a).mpr
        refine ⟨x k,works.2 k,?_⟩
        simpa only [v,update_idem,update_eq_self] using works.1
      intro s
      by_cases e : s=k
      · rw [e]; simp [v,bounded]
      unfold v
      rw [update_of_ne e]
      exact works.2 s
    obtain ⟨h,u⟩ := ih _ _ free.2 r g
    obtain ⟨z,bd,le⟩ := (remove_iff _ _ _).mp h.1
    rw [maximize]
    refine ⟨raised bd le h.2,?_⟩
    rw [exact_write,update_of_ne free.1]
    unfold v at u
    rwa [update_of_ne free.1] at u

variable (i : S) (ks : List S) (a : Expr S)

def accepts : Bool :=
  let x := maximize i ks a
  decide (Piecewise.read x a ≤ 0) &&
    (i::ks).all (fun k => decide ((-6:ℚ) ≤ x k ∧ x k ≤ 6))

theorem checked (full : ∀ s, s ∈ i::ks) :
    accepts i ks a = true ↔ feasible a (Piecewise.cast (maximize i ks a)) := by
  simp only [accepts,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    feasible,← agree,bounded,Piecewise.cast]
  constructor
  · rintro ⟨le,bd⟩
    exact ⟨by exact_mod_cast le,fun s => by exact_mod_cast bd s (full s)⟩
  rintro ⟨le,bd⟩
  exact ⟨by exact_mod_cast le,fun s _ => by exact_mod_cast bd s⟩

theorem solves (free : i ∉ ks) (full : ∀ s, s ∈ i::ks)
    {x : S → ℝ} (works : feasible a x) :
    feasible a (Piecewise.cast (maximize i ks a)) ∧ x i ≤ Piecewise.cast (maximize i ks a) i :=
  optimize i ks a x free (fun s ne no => False.elim
    (no ((List.mem_cons.mp (full s)).resolve_left ne))) works

theorem decides (free : i ∉ ks) (full : ∀ s, s ∈ i::ks) :
    accepts i ks a = true ↔ ∃ x : S → ℝ, feasible a x := by
  rw [checked i ks a full]
  exact ⟨fun h => ⟨_,h⟩,fun ⟨_,h⟩ => (solves i ks a free full h).1⟩

#print axioms solves
#print axioms decides
end DoubleSix.Eliminate
