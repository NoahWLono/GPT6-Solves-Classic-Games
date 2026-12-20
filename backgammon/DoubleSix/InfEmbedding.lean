import DoubleSix.InfBracket

/-! Move a single transcendental real upward by a positive
infinitesimal while preserving all field operations. This is an
ordered embedding into a fixed ultrapower, not an endomorphism
of the reals. -/
namespace DoubleSix.Inf
noncomputable section
open Hyperreal Polynomial

section
variable {K : Type} [Field K] {e : K →+* ℝ} {f : K →+* ℝ*}
  {x : ℝ} {u : ℝ*}

private theorem to_eval {A : Type} [CommRing A] (m : K →+* A) (v : A) (p : K[X]) :
    eval₂RingHom m v p = eval₂ m v p := rfl

def generated (e : K →+* ℝ) (f : K →+* ℝ*) (x : ℝ) (u : ℝ*) :=
  graph (eval₂RingHom e x) (eval₂RingHom f u)

theorem base_mem (k : K) : (e k,f k) ∈ generated e f x u := by
  have t := graph_mem (eval₂RingHom e x) (eval₂RingHom f u) (C k)
  simpa only [to_eval,eval₂_C] using t

theorem added (e : K →+* ℝ) (f : K →+* ℝ*) (x : ℝ) (u : ℝ*) :
    (x,u) ∈ generated e f x u := by
  simpa only [to_eval,eval₂_X] using
    graph_mem (eval₂RingHom e x) (eval₂RingHom f u) X

theorem independent (near : ∀ k, IsSt (f k) (e k))
    (free : ¬∃ p : K[X], p≠0 ∧ eval₂ e x p=0) (close : IsSt u x) :
    Good (generated e f x u) := by
  apply graph_good _ _ (matching near close)
  intro p root
  have z : p=0 := by_contra fun nz => free ⟨p,nz,root⟩
  rw [z,map_zero]

theorem enlarge [CharZero K] (near : ∀ k, IsSt (f k) (e k)) (x : ℝ) :
    ∃ u, Good (generated e f x u) := by
  by_cases dep : ∃ p : K[X], p≠0 ∧ eval₂ e x p=0
  · obtain ⟨p,z,nz,div⟩ := minimal e x dep
    obtain ⟨u,close,vanish⟩ := nearby near z nz
    refine ⟨u,graph_good _ _ (matching near close) ?_⟩
    intro q g
    obtain ⟨r,rfl⟩ := div q g
    rw [map_mul,to_eval,vanish,zero_mul]
  exact ⟨x,independent near dep (isSt_refl_real x)⟩
end

theorem complete {d : Graph} (maximal : Maximal Good d) (x : ℝ) :
    ∃ u, (x,u) ∈ d := by
  have h := maximal.1
  let e : h.domain →+* ℝ := h.domain.subtype
  let f := h.morph
  have near : ∀ k, IsSt (f k) (e k) := h.standard
  obtain ⟨u,ok⟩ := enlarge near x
  have le : d ⊆ generated e f x u := by
    rintro ⟨a,b⟩ m
    let t : h.domain := ⟨a,⟨b,m⟩⟩
    have g : b=f t := h.determined m (h.sent t)
    rw [g]
    exact base_mem (e:=e) t
  exact ⟨u,maximal.2 ok le (added e f x u)⟩

theorem embedding {z : ℝ} (hz : Transcendental ℚ z) :
    ∃ f : ℝ →+* ℝ*, (∀ x, IsSt (f x) x) ∧ (z:ℝ*) < f z := by
  let u := (z:ℝ*) + epsilon
  have near : IsSt u z := by
    simpa only [add_zero] using (isSt_refl_real z).add infinitesimal_epsilon
  have free : ¬∃ p : ℚ[X], p≠0 ∧ eval₂ (Rat.castHom ℝ) z p=0 := by
    rintro ⟨p,h,g⟩
    exact hz ⟨p,h,g⟩
  have base := independent (e:=Rat.castHom ℝ) (f:=Rat.castHom ℝ*) rat_st free near
  obtain ⟨d,le,maximal⟩ := base.extend
  choose f hf using complete maximal
  have h := maximal.1
  let F : ℝ →+* ℝ* :=
    { toFun := f
      map_zero' := h.determined (hf _) h.zero
      map_one' := h.determined (hf _) h.one
      map_add' := fun a b => h.determined (hf _) (h.add (hf a) (hf b))
      map_mul' := fun a b => h.determined (hf _) (h.mul (hf a) (hf b)) }
  refine ⟨F,fun x => h.close (hf x),?_⟩
  have moved : F z = u := h.determined (hf z) (le (added _ _ _ _))
  rw [moved]
  exact lt_add_of_pos_right _ epsilon_pos

#print axioms embedding
end
end DoubleSix.Inf
