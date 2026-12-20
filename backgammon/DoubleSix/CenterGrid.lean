import DoubleSix.CenterMetric

/-! Ceiling iteration on a known exact integer grid, including
asynchronous component updates. Upward rounding is intentional:
a stationary grid point is an upper barrier for the real operator. -/
namespace DoubleSix.Ceiling
noncomputable section
variable {S : Type} (F : (S → ℝ) → S → ℝ) (d : ℝ)

def read (x : S → ℤ) (s : S) := (x s : ℝ)/d
def sweep (x : S → ℤ) (s : S) : ℤ := ⌈d*F (read d x) s⌉

variable {F d} {x y : S → ℤ}
theorem read_mono (hd : 0 < d) : Monotone (read (S:=S) d) :=
  fun _ _ h s => div_le_div_of_nonneg_right (Int.cast_le.mpr (h s)) hd.le

theorem upper (hd : 0 < d) (s : S) :
    sweep F d x s ≤ y s ↔ F (read d x) s ≤ read d y s := by
  rw [sweep,Int.ceil_le,read,le_div_iff₀ hd,mul_comm]

theorem below (hd : 0 < d) : F (read d x) ≤ read d (sweep F d x) :=
  fun s => (upper hd s).mp le_rfl

theorem mono (hf : Monotone F) (hd : 0 < d) : Monotone (sweep F d) :=
  fun _ _ h s => (upper hd s).mpr ((hf (read_mono hd h) s).trans (below hd s))

structure Target (F : (S → ℝ) → S → ℝ) (d : ℝ) (a : S → ℤ) : Prop where
  positive : 0 < d
  increasing : Monotone F
  fixed : F (read d a) = read d a
  compare : ∀ y : S → ℝ, F y ≤ y → read d a ≤ y

namespace Target
variable {a : S → ℤ} (t : Target F d a)
include t

theorem safe (h : x ≤ a) : sweep F d x ≤ a := by
  intro s
  rw [upper t.positive]
  exact ((t.increasing (read_mono t.positive h)).trans_eq t.fixed) s

theorem finish (h : x ≤ a) (done : sweep F d x ≤ x) : x = a := by
  have u := t.compare (read d x) (fun s => (upper t.positive s).mp (done s))
  apply le_antisymm h
  intro s
  apply Int.cast_le (R:=ℝ) |>.mp
  exact (div_le_div_iff_of_pos_right t.positive).mp (u s)

def pending (F : (S → ℝ) → S → ℝ) (d : ℝ) (a x : S → ℤ) :=
  x ≤ a ∧ x ≤ sweep F d x

theorem start (h : x ≤ a) (floor : read d x ≤ F (read d x)) :
    pending F d a x := by
  refine ⟨h,fun s => Int.cast_le (R:=ℝ) |>.mp ?_⟩
  exact (div_le_div_iff_of_pos_right t.positive).mp ((floor.trans (below t.positive)) s)

theorem update (p : pending F d a x) (up : x ≤ y) (allowed : y ≤ sweep F d x) :
    pending F d a y :=
  ⟨allowed.trans (t.safe p.1),allowed.trans (mono t.increasing t.positive up)⟩

theorem unique_stop (h : pending F d a x) : sweep F d x = x ↔ x = a := by
  refine ⟨fun e => t.finish h.1 e.le,fun e => ?_⟩
  subst x
  exact le_antisymm (t.safe le_rfl) h.2

theorem decreases [Fintype S] (p : pending F d a x) (up : x < y) (allowed : y ≤ sweep F d x) :
    (∑ s, (a s-y s).toNat) < ∑ s, (a s-x s).toNat := by
  have h := (t.update p up.le allowed).1
  have z : ∃ s, x s < y s := by
    by_contra! no
    exact up.2 no
  obtain ⟨s,e⟩ := z
  apply Finset.sum_lt_sum
  · intro v _
    have H : x v ≤ y v := up.le v
    omega
  exact ⟨s,Finset.mem_univ _,by have v : y s ≤ a s := h s;omega⟩

theorem enough [Fintype S] (m : ℕ) (p : pending F d a x)
    (budget : (∑ s, (a s-x s).toNat) ≤ m) : (sweep F d)^[m] x = a := by
  induction m generalizing x with
  | zero =>
    by_cases e : sweep F d x = x
    · exact (t.unique_stop p).mp e
    have less := t.decreases p (lt_of_le_of_ne p.2 (Ne.symm e)) le_rfl
    omega
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    by_cases e : sweep F d x = x
    · have eq := Function.IsFixedPt.iterate e m
      rw [e,eq]
      exact (t.unique_stop p).mp e
    have less := t.decreases p (lt_of_le_of_ne p.2 (Ne.symm e)) le_rfl
    exact ih (t.update p p.2 le_rfl) (by omega)

#print axioms finish
#print axioms update
#print axioms decreases
#print axioms enough
end Target

open Arena

theorem bounded [Fintype S] (G : Layout S) (g : Game G) {a : S → ℤ}
    (hd : 0 < d) (grid : value G g = read d a) : Target (T G g) d a := by
  refine ⟨hd,Arena.mono G g,?_,?_⟩
  · rw [← grid,equation]
  intro z h
  rw [← grid]
  exact (enclose _ _ _ _ (equation _ _).ge h).2

#print axioms bounded
end
end DoubleSix.Ceiling
