import Mathlib.Data.Real.Hyperreal
import Mathlib.Algebra.Field.Subfield.Defs
import Mathlib.Order.Zorn
import Mathlib.Tactic.Ring

/-! Partial near-identity embeddings into a fixed ultrapower.
The graph formulation makes it possible to take chain unions. -/
namespace DoubleSix.Inf
noncomputable section
open Hyperreal

abbrev Graph := Set (ℝ × ℝ*)

structure Good (d : Graph) : Prop where
  zero : (0,0) ∈ d
  one : (1,1) ∈ d
  add : ∀ {x u y v}, (x,u) ∈ d → (y,v) ∈ d → (x+y,u+v) ∈ d
  neg : ∀ {x u}, (x,u) ∈ d → (-x,-u) ∈ d
  mul : ∀ {x u y v}, (x,u) ∈ d → (y,v) ∈ d → (x*y,u*v) ∈ d
  inv : ∀ {x u}, (x,u) ∈ d → (x⁻¹,u⁻¹) ∈ d
  close : ∀ {x u}, (x,u) ∈ d → IsSt u x
  kernel : ∀ {u}, (0,u) ∈ d → u=0

namespace Good
variable {d : Graph} (h : Good d)
include h

theorem determined {x u v} (p : (x,u) ∈ d) (q : (x,v) ∈ d) : u = v := by
  have z := h.add p (h.neg q)
  rw [add_neg_cancel] at z
  exact sub_eq_zero.mp (by simpa only [sub_eq_add_neg] using h.kernel z)

def domain : Subfield ℝ where
  carrier := {x | ∃ u, (x,u) ∈ d}
  zero_mem' := ⟨_,h.zero⟩
  one_mem' := ⟨_,h.one⟩
  add_mem' := by
    rintro _ _ ⟨u,p⟩ ⟨v,q⟩
    exact ⟨_,h.add p q⟩
  neg_mem' := by
    rintro _ ⟨u,p⟩
    exact ⟨_,h.neg p⟩
  mul_mem' := by
    rintro _ _ ⟨u,p⟩ ⟨v,q⟩
    exact ⟨_,h.mul p q⟩
  inv_mem' := by
    rintro _ ⟨u,p⟩
    exact ⟨_,h.inv p⟩

def send (x : h.domain) : ℝ* :=
  Classical.choose (show ∃ u, (x.val,u) ∈ d from x.property)

theorem sent (x : h.domain) : (x.val,h.send x) ∈ d :=
  Classical.choose_spec (show ∃ u, (x.val,u) ∈ d from x.property)

def morph : h.domain →+* ℝ* where
  toFun := h.send
  map_zero' := h.determined (h.sent 0) h.zero
  map_one' := h.determined (h.sent 1) h.one
  map_add' x y := h.determined (h.sent (x+y)) (h.add (h.sent x) (h.sent y))
  map_mul' x y := h.determined (h.sent (x*y)) (h.mul (h.sent x) (h.sent y))

theorem standard (x : h.domain) : IsSt (h.morph x) x.val := h.close (h.sent x)

theorem extend : ∃ m : Graph, d ⊆ m ∧ Maximal Good m := by
  apply zorn_subset_nonempty {s : Graph | Good s} _ d h
  intro c hc chain nonempty
  obtain ⟨b,bm⟩ := nonempty
  have start : Good b := hc bm
  have pair (x y) (hx : x ∈ ⋃₀ c) (hy : y ∈ ⋃₀ c) :
      ∃ e ∈ c, x ∈ e ∧ y ∈ e := by
    obtain ⟨s,ms,xs⟩ := Set.mem_sUnion.mp hx
    obtain ⟨t,mt,yt⟩ := Set.mem_sUnion.mp hy
    rcases chain.total ms mt with l|r
    · exact ⟨t,mt,l xs,yt⟩
    exact ⟨s,ms,xs,r yt⟩
  refine ⟨⋃₀ c,?_,fun _ m => Set.subset_sUnion_of_mem m⟩
  change Good (⋃₀ c)
  refine ⟨Set.mem_sUnion.mpr ⟨_,bm,start.zero⟩,
    Set.mem_sUnion.mpr ⟨_,bm,start.one⟩,?_,?_,?_,?_,?_,?_⟩
  · intro _ _ _ _ p q
    obtain ⟨e,m,u,v⟩ := pair _ _ p q
    exact Set.mem_sUnion.mpr ⟨e,m,(show Good e from hc m).add u v⟩
  · intro _ _ p
    obtain ⟨e,m,u⟩ := Set.mem_sUnion.mp p
    exact Set.mem_sUnion.mpr ⟨e,m,(show Good e from hc m).neg u⟩
  · intro _ _ _ _ p q
    obtain ⟨e,m,u,v⟩ := pair _ _ p q
    exact Set.mem_sUnion.mpr ⟨e,m,(show Good e from hc m).mul u v⟩
  · intro _ _ p
    obtain ⟨e,m,u⟩ := Set.mem_sUnion.mp p
    exact Set.mem_sUnion.mpr ⟨e,m,(show Good e from hc m).inv u⟩
  · intro _ _ p
    obtain ⟨e,m,u⟩ := Set.mem_sUnion.mp p
    exact (show Good e from hc m).close u
  intro _ p
  obtain ⟨e,m,u⟩ := Set.mem_sUnion.mp p
  exact (show Good e from hc m).kernel u

#print axioms extend
end Good
end
end DoubleSix.Inf
