import DoubleSix.InfEmbedding

/-! Real representatives for a finite calculation evaluated through
an infinitesimal embedding. Ties are preserved on a common large set. -/
namespace DoubleSix.Inf
noncomputable section
open Hyperreal Filter

structure Shift where
  map : ℝ →+* ℝ*
  near : ∀ x, IsSt (map x) x

namespace Shift
variable (p : Shift)

def atStep (x : ℝ) : ℕ → ℝ := (ofSeq_surjective (p.map x)).choose

def Shows (x : ℝ) (a : ℕ → ℝ) := ofSeq a = p.map x

theorem itself (x : ℝ) : p.Shows x (p.atStep x) :=
  (ofSeq_surjective (p.map x)).choose_spec

theorem natural (k : ℕ) : p.Shows k (fun _ => k) := by
  change ordinary (k:ℝ) = p.map k
  rw [map_natCast,map_natCast]

theorem rational (q : ℚ) : p.Shows q (fun _ => q) := by
  change ordinary (q:ℝ) = p.map q
  rw [map_ratCast,map_ratCast]

theorem zero : p.Shows 0 (fun _ => 0) := by simpa using p.natural 0
theorem one : p.Shows 1 (fun _ => 1) := by simpa using p.natural 1

variable {p} {x y : ℝ} {a b : ℕ → ℝ}

theorem Shows.eq (hx : p.Shows x a) (hy : p.Shows x b) :
    ∀ᶠ i in hyperfilter ℕ, a i = b i := equal.mp (hx.trans hy.symm)

theorem Shows.lt (hx : p.Shows x a) (hy : p.Shows y b) (h : x < y) :
    ∀ᶠ i in hyperfilter ℕ, a i < b i := by
  apply ofSeq_lt_ofSeq.mp
  rw [show ofSeq a = _ from hx,show ofSeq b = _ from hy]
  exact (p.near _).lt (p.near _) h

theorem Shows.le (hx : p.Shows x a) (hy : p.Shows y b) (h : x ≤ y) :
    ∀ᶠ i in hyperfilter ℕ, a i ≤ b i := by
  rcases h.eq_or_lt with e|l
  · subst y; exact (hx.eq hy).mono fun _ w => w.le
  exact (hx.lt hy l).mono fun _ w => w.le

theorem Shows.congr (hx : p.Shows x a) (e : ∀ᶠ i in hyperfilter ℕ, a i = b i) :
    p.Shows x b := (equal.mpr e).symm.trans hx

theorem Shows.add (hx : p.Shows x a) (hy : p.Shows y b) :
    p.Shows (x+y) (fun i => a i+b i) := by
  change ofSeq a + ofSeq b = p.map (x+y)
  rw [map_add,← show ofSeq a = _ from hx,← show ofSeq b = _ from hy]

theorem Shows.mul (hx : p.Shows x a) (hy : p.Shows y b) :
    p.Shows (x*y) (fun i => a i*b i) := by
  change ofSeq a * ofSeq b = p.map (x*y)
  rw [map_mul,← show ofSeq a = _ from hx,← show ofSeq b = _ from hy]

theorem Shows.div (hx : p.Shows x a) (hy : p.Shows y b) :
    p.Shows (x/y) (fun i => a i/b i) := by
  change ofSeq a / ofSeq b = p.map (x/y)
  rw [map_div₀,← show ofSeq a = _ from hx,← show ofSeq b = _ from hy]

theorem Shows.pow (hx : p.Shows x a) (k : ℕ) :
    p.Shows (x^k) (fun i => a i^k) := by
  unfold Shows
  rw [← raise,map_pow,← show ofSeq a = _ from hx]

theorem Shows.min (hx : p.Shows x a) (hy : p.Shows y b) :
    p.Shows (min x y) (fun i => min (a i) (b i)) := by
  rcases le_total x y with h|h
  · rw [min_eq_left h]
    exact hx.congr ((hx.le hy h).mono fun _ w => (min_eq_left w).symm)
  rw [min_eq_right h]
  exact hy.congr ((hy.le hx h).mono fun _ w => (min_eq_right w).symm)

theorem Shows.max (hx : p.Shows x a) (hy : p.Shows y b) :
    p.Shows (max x y) (fun i => max (a i) (b i)) := by
  rcases le_total x y with h|h
  · rw [max_eq_right h]
    exact hy.congr ((hx.le hy h).mono fun _ w => (max_eq_right w).symm)
  rw [max_eq_left h]
  exact hx.congr ((hy.le hx h).mono fun _ w => (max_eq_left w).symm)

theorem sum {T : Type} (xs : List T) (u : T → ℝ) (v : ℕ → T → ℝ)
    (h : ∀ t, p.Shows (u t) (fun i => v i t)) :
    p.Shows (xs.map u).sum (fun i => (xs.map (v i)).sum) := by
  induction xs with
  | nil => exact p.zero
  | cons t ts ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (h _).add ih

theorem improved {z : ℝ} (free : Transcendental ℚ z) :
    ∃ f : Shift, ∀ᶠ i in hyperfilter ℕ, z < f.atStep z i := by
  obtain ⟨p,close,gt⟩ := embedding free
  let v : Shift := ⟨p,close⟩
  refine ⟨v,(ofSeq_lt_ofSeq (f:=fun _ => z) (g:=v.atStep z)).mp ?_⟩
  rw [show ofSeq (v.atStep z) = v.map z from v.itself z]
  exact gt

#print axioms improved
end Shift
end
end DoubleSix.Inf
