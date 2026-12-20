import DoubleSix.Hull

/-! On the limit set, directed ratios are preserved. The translation
lemma is a compact version of the abelian orbit argument of Lemmens
and Scheutzow, with the power of a single fixed map as the translation. -/
namespace DoubleSix.Orbit.Motion
open Filter Topology Function Set
variable (m : Motion) {x y z : V}

theorem commute (x : V) (n k : ℕ) :
    m.f^[n] (m.f^[k] x) = m.f^[k] (m.f^[n] x) := by
  rw [← iterate_add_apply,Nat.add_comm,iterate_add_apply]

theorem regular_le (hx : x ∈ m.hull) (hy : y ∈ m.hull) (n : ℕ) :
    ratio y (m.f^[n] y) ≤ ratio x (m.f^[n] x) := by
  obtain ⟨k,h⟩ := m.dense hx hy
  have z := m.transport (fun i => m.closed (m.subset hx) _) (m.subset hy) h n
  apply le_of_tendsto_of_tendsto' (limit h z (m.safe (m.invariant hy _))) tendsto_const_nhds
  intro i
  dsimp only
  rw [m.commute x n]
  exact m.shrink (m.subset hx) (m.closed (m.subset hx) n) _

theorem regular (hx : x ∈ m.hull) (hy : y ∈ m.hull) (n : ℕ) :
    ratio x (m.f^[n] x) = ratio y (m.f^[n] y) :=
  le_antisymm (m.regular_le hy hx n) (m.regular_le hx hy n)

theorem iso (hx : x ∈ m.hull) (hy : y ∈ m.hull) (n : ℕ) :
    ratio (m.f^[n] x) (m.f^[n] y) = ratio x y := by
  obtain ⟨k,h⟩ := m.dense hx hy
  have z := m.transport (fun i => m.closed (m.subset hx) _) (m.subset hy) h n
  have a := limit (tendsto_const_nhds (x:=m.f^[n] x)) z (m.safe (m.invariant hy n))
  have b := limit (tendsto_const_nhds (x:=x)) h (m.safe hy)
  apply tendsto_nhds_unique a
  apply b.congr
  intro i
  rw [m.commute x n (k i),m.regular hx (m.invariant hx n) (k i)]

theorem cancel (hx : x ∈ m.hull) (hy : y ∈ m.hull) (n : ℕ)
    (eq : m.f^[n] x = m.f^[n] y) : x = y := by
  have a := m.iso hx hy n
  have b := m.iso hy hx n
  rw [eq,self (m.safe (m.invariant hy _))] at a b
  exact le_antisymm ((order (m.safe hy)).mp a.ge) ((order (m.safe hx)).mp b.ge)

theorem onto (hx : x ∈ m.hull) (n : ℕ) :
    ∃ z ∈ m.hull, m.f^[n] z = x := by
  obtain ⟨k,h⟩ := m.dense (m.invariant hx n) hx
  obtain ⟨z,hz,φ,p,a⟩ := m.small.tendsto_subseq (fun i => m.invariant hx (k i))
  have b := m.transport (fun i => m.closed (m.subset hx) _) (m.subset hz) a n
  refine ⟨z,hz,tendsto_nhds_unique b ?_⟩
  exact Tendsto.congr (fun i => m.commute x (k (φ i)) n)
    (h.comp p.tendsto_atTop)

theorem translate (hx : x ∈ m.hull) (hy : y ∈ m.hull) (hz : z ∈ m.hull) :
    ∃ w ∈ m.hull, ratio z w = ratio x y ∧ ratio w z = ratio y x ∧
      ratio y w = ratio x z := by
  obtain ⟨k,h⟩ := m.dense hx hz
  obtain ⟨w,hw,φ,p,a⟩ := m.small.tendsto_subseq (fun i => m.invariant hy (k i))
  have b := h.comp p.tendsto_atTop
  refine ⟨w,hw,?_,?_,?_⟩
  · apply tendsto_nhds_unique (limit b a (m.safe hw))
    exact Tendsto.congr (fun i => (m.iso hx hy (k (φ i))).symm)
      tendsto_const_nhds
  · apply tendsto_nhds_unique (limit a b (m.safe hz))
    exact Tendsto.congr (fun i => (m.iso hy hx (k (φ i))).symm)
      tendsto_const_nhds
  · apply tendsto_nhds_unique (limit tendsto_const_nhds a (m.safe hw))
    exact Tendsto.congr (fun i => m.regular hx hy (k (φ i)))
      (limit tendsto_const_nhds b (m.safe hz))

theorem incomparable (hx : x ∈ m.hull) (hy : y ∈ m.hull) (ne : x ≠ y) :
    1 < ratio x y := by
  by_contra! le
  obtain ⟨z,hz,great⟩ := m.small.exists_isMaxOn m.nonempty
    (f:=fun u => ∑ i, u i) (continuous_finset_sum _ (fun i _ => continuous_apply i)).continuousOn
  obtain ⟨w,hw,a,b,_⟩ := m.translate hx hy hz
  have zw := (order (m.safe hw)).mp (a.le.trans le)
  have eq : w = z := by
    by_contra e
    obtain ⟨i,di⟩ := Function.ne_iff.mp e
    have lt := Finset.sum_lt_sum (s:=Finset.univ) (fun j _ => zw j)
      ⟨i,Finset.mem_univ i,lt_of_le_of_ne (zw i) (Ne.symm di)⟩
    exact (not_le.mpr lt) (great hw)
  rw [eq,self (m.safe hz)] at b
  exact ne (le_antisymm ((order (m.safe hy)).mp le) ((order (m.safe hx)).mp b.ge))

end DoubleSix.Orbit.Motion
