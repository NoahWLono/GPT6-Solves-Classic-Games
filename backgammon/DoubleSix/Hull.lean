import DoubleSix.Ratio

/-! A compact positive invariant set with directed nonexpansion.
Every forward limit point can approximate every other one. -/
namespace DoubleSix.Orbit
open Filter Topology Function Set
open TopologicalSpace.FirstCountableTopology (tendsto_subseq)

structure Motion where
  f : V → V
  box : Set V
  compact : IsCompact box
  inside : ∀ {x}, x ∈ box → Pos x
  stay : ∀ {x}, x ∈ box → f x ∈ box
  move : ∀ {x y}, x ∈ box → y ∈ box → ratio (f x) (f y) ≤ ratio x y
  start : V
  init : start ∈ box

namespace Motion
variable (m : Motion) {x y z : V}

theorem closed {x : V} (h : x ∈ m.box) (n : ℕ) : m.f^[n] x ∈ m.box := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iterate_succ_apply']; exact m.stay ih

theorem shrink {x y : V} (hx : x ∈ m.box) (hy : y ∈ m.box) (n : ℕ) :
    ratio (m.f^[n] x) (m.f^[n] y) ≤ ratio x y := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply',iterate_succ_apply']
    exact (m.move (m.closed hx n) (m.closed hy n)).trans ih

theorem transfer {u v : ℕ → V} {y : V} (x0 : x ∈ m.box) (y0 : y ∈ m.box)
    (hu : ∀ i, u i ∈ m.box) (hv : ∀ i, v i ∈ m.box)
    (a : Tendsto u atTop (𝓝 x)) (b : Tendsto v atTop (𝓝 y))
    (k : ℕ → ℕ) (e : ∀ i, m.f^[k i] (u i) = v i) :
    Tendsto (fun i => m.f^[k i] x) atTop (𝓝 y) := by
  have p := m.inside x0
  have q := m.inside y0
  have t := (limit (tendsto_const_nhds (x:=x)) a p).mul (limit b tendsto_const_nhds q)
  have s := (limit (tendsto_const_nhds (x:=y)) b q).mul (limit a (tendsto_const_nhds (x:=x)) p)
  rw [self p,self q,mul_one] at t s
  refine approach q (fun i => m.inside (m.closed x0 _)) t s ?_ ?_
  · intro i
    refine (triangle (m.inside (m.closed x0 (k i))) (m.inside (hv i)) q).trans ?_
    apply mul_le_mul_of_nonneg_right _ (positive (m.inside (hv i)) q).le
    rw [← e]; exact m.shrink x0 (hu i) _
  intro i
  refine (triangle q (m.inside (hv i)) (m.inside (m.closed x0 (k i)))).trans ?_
  apply mul_le_mul_of_nonneg_left _ (positive q (m.inside (hv i))).le
  rw [← e]; exact m.shrink (hu i) x0 _

def path (n : ℕ) := m.f^[n] m.start
def hull := {x | MapClusterPt x atTop m.path}

theorem in_box (n : ℕ) : m.path n ∈ m.box := m.closed m.init n

theorem nonempty : m.hull.Nonempty := by
  obtain ⟨p,_,φ,hφ,h⟩ := m.compact.tendsto_subseq m.in_box
  exact ⟨p,MapClusterPt.of_comp hφ.tendsto_atTop h.mapClusterPt⟩

theorem subset : m.hull ⊆ m.box := by
  intro x h
  obtain ⟨φ,_,e⟩ := tendsto_subseq (show MapClusterPt x atTop m.path from h)
  exact m.compact.isClosed.mem_of_tendsto e (Eventually.of_forall fun i => m.in_box _)

theorem safe (h : x ∈ m.hull) : Pos x := m.inside (m.subset h)

theorem small : IsCompact m.hull := m.compact.of_isClosed_subset
  isClosed_setOf_clusterPt m.subset

theorem transport {u : ℕ → V} (hu : ∀ i, u i ∈ m.box) (x0 : x ∈ m.box)
    (a : Tendsto u atTop (𝓝 x)) (n : ℕ) :
    Tendsto (fun i => m.f^[n] (u i)) atTop (𝓝 (m.f^[n] x)) := by
  have p := m.inside x0
  have t := limit a (tendsto_const_nhds (x:=x)) p
  have s := limit (tendsto_const_nhds (x:=x)) a p
  rw [self p] at t s
  exact approach (m.inside (m.closed x0 n)) (fun i => m.inside (m.closed (hu i) n))
    t s (fun i => m.shrink (hu i) x0 n) (fun i => m.shrink x0 (hu i) n)

theorem invariant (h : x ∈ m.hull) (n : ℕ) : m.f^[n] x ∈ m.hull := by
  obtain ⟨φ,mono,e⟩ := tendsto_subseq (show MapClusterPt x atTop m.path from h)
  have a : StrictMono (fun i => n+φ i) := fun i j h => Nat.add_lt_add_left (mono h) _
  apply MapClusterPt.of_comp a.tendsto_atTop
  apply Tendsto.mapClusterPt
  have z := m.transport (fun i => m.in_box _) (m.subset h) e n
  simpa only [comp_def,path,iterate_add_apply] using z

theorem dense (hx : x ∈ m.hull) (hy : y ∈ m.hull) :
    ∃ k : ℕ → ℕ, Tendsto (fun i => m.f^[k i] x) atTop (𝓝 y) := by
  obtain ⟨φ,mp,a⟩ := tendsto_subseq (show MapClusterPt x atTop m.path from hx)
  obtain ⟨ψ,mq,b⟩ := tendsto_subseq (show MapClusterPt y atTop m.path from hy)
  let k := fun i => ψ (φ i) - φ i
  refine ⟨k,m.transfer (m.subset hx) (m.subset hy) (fun i => m.in_box _)
    (fun i => m.in_box _) a (b.comp mp.tendsto_atTop) k ?_⟩
  intro i
  simp only [comp_def,path,k,← iterate_add_apply]
  exact congrArg (fun j => m.f^[j] m.start) (Nat.sub_add_cancel (mq.id_le (φ i)))

end Motion
end DoubleSix.Orbit
