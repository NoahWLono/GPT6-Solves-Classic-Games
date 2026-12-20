import DoubleSix.TiltTests
import DoubleSix.TiltSegment

/-! The actual phase boundary is a rational number. The perturbation
acts simultaneously on all state prices and the award multiplier.
No matrix inverse, branch selection or uniqueness argument is needed. -/
namespace DoubleSix.Tilt
open DoubleSix.Rules DoubleSix.Arena DoubleSix.Unlimited
open DoubleSix.Rational DoubleSix.Germ
open Filter Topology Set Function

variable {r : ℝ} {x : Vector}

theorem edge_rat (p : Projection) (localMax : ∀ᶠ t in 𝓝 0, along p r t ≤ r) :
    RatValue r := by
  obtain ⟨a,b,h,all⟩ := mem_nhds_iff_exists_Ioo_subset.mp localMax
  have left : along p r (a/2) ≤ r :=
    all (show a/2 ∈ Ioo a b from ⟨by linarith [h.1],by linarith [h.1,h.2]⟩)
  have right : along p r (b/2) ≤ r :=
    all (show b/2 ∈ Ioo a b from ⟨by linarith [h.1,h.2],by linarith [h.2]⟩)
  refine ⟨p.f r,?_⟩
  change lift p r = r
  unfold along at left right
  rcases lt_trichotomy (lift p r) r with less|equal|more
  · linarith only [left,mul_pos_of_neg_of_neg h.1 (sub_neg.mpr less)]
  · exact equal
  linarith only [right,mul_pos h.2 (sub_pos.mpr more)]

theorem freeze (p : Projection) (good : x ≤ update r x) :
    ∀ᶠ t in 𝓝 0, path p x t ≤ update (along p r t) (path p x t) := by
  apply eventually_all.mpr
  intro s
  filter_upwards [stable_update p r x s,respects p (good s)] with t eq e
  rw [eq]
  exact e

theorem critical_rat : RatValue critical := by
  obtain ⟨p⟩ := exists_projection
  obtain ⟨x,good,ok⟩ := (witness start stop).mp le_rfl
  apply edge_rat p
  filter_upwards [freeze p good,stable_opening p critical x,respects p ok,
    respects p start,respects p stop] with t g e a lo hi
  have f (n : ℕ) : along p n t = n := by
    simp [along,lift_rat p (show RatValue n from ⟨n,by norm_num⟩)]
  norm_num at f
  have c : along p 0 t = 0 := by simpa using f 0
  have d : along p 1 t = 1 := by simpa using f 1
  have m : along p 2 t = 2 := by simpa using f 2
  rw [d] at lo
  rw [m] at hi
  rw [c] at a
  exact (witness lo hi).mpr ⟨path p x t,g,e.symm ▸ a⟩

theorem greatest_rat (lo : 1 ≤ r) (hi : r ≤ 2) (rat : RatValue r) :
    ∃ x, boxed x ∧ update r x=x ∧ Tendsto (fun n => (update r)^[n] high) atTop (𝓝 x) ∧
      ∀ s, RatValue (x s) := by
  obtain ⟨x,box,fixed,conv⟩ := extremes lo hi
  refine ⟨x,box,fixed,conv,?_⟩
  obtain ⟨p⟩ := exists_projection
  have small : ∀ᶠ t in 𝓝 0, path p x t ≤ high := by
    apply eventually_all.mpr
    intro s
    filter_upwards [respects p (box s).2] with t le
    simpa only [path,high,along,lift_rat p (x:=6) ⟨6,by norm_num⟩,sub_self,mul_zero,add_zero] using le
  intro s
  apply edge_rat p
  filter_upwards [small,freeze p fixed.ge] with t b g
  have eq : along p r t = r := by simp [along,lift_rat _ rat]
  rw [eq] at g
  have inc := (update_mono r).monotone_iterate_of_le_map g
  have ord : path p x t ≤ x := by
    apply ge_of_tendsto conv
    apply Eventually.of_forall
    intro n
    exact (inc (Nat.zero_le n)).trans ((update_mono r).iterate n b)
  exact ord s

theorem critical_book :
    RatValue critical ∧ ∃ x : Vector, (∀ s, RatValue (x s)) ∧
      boxed x ∧ update critical x=x ∧ 0 ≤ opening critical x := by
  obtain ⟨x,b,e,c,a⟩ := greatest_rat start stop critical_rat
  exact ⟨critical_rat,x,a,b,e,ge_of_tendsto (squeeze_W start stop e c)
    (Eventually.of_forall threshold.2.2)⟩

#print axioms critical_rat
#print axioms critical_book
end DoubleSix.Tilt
