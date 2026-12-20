import DoubleSix.Isometry

/-!
A scalar binary label from multiplicatively extreme pairs.
Extending a tight ratio to a maximal one separates the original pair.
This adapts the antichain argument of Lemmens and Scheutzow to the
compact limit set itself, without assuming it is finite.
-/
namespace DoubleSix.Orbit.Motion
open Filter Topology Function Set
variable (m : Motion) {x y z : V}

def First (x z : V) : Prop :=
  ∀ u ∈ m.hull, u ≠ x → ratio u z ≠ ratio u x * ratio x z

theorem ratio_cont (x : V) : ContinuousOn (ratio x) m.hull :=
  fun _ h => limit tendsto_const_nhds nhdsWithin_le_nhds (m.safe h)

theorem extend (hx : x ∈ m.hull) (hy : y ∈ m.hull) :
    ∃ z ∈ m.hull, m.First x z ∧ ratio x z = ratio x y * ratio y z := by
  let s := {z | z ∈ m.hull ∧ ratio x z = ratio x y * ratio y z}
  have cl : IsClosed s := m.small.isClosed.isClosed_eq (m.ratio_cont x)
    (continuousOn_const.mul (m.ratio_cont y))
  have sub : s ⊆ m.hull := fun _ h => h.1
  have yes : y ∈ s := ⟨hy,by rw [self (m.safe hy),mul_one]⟩
  obtain ⟨z,⟨hz,eq⟩,top⟩ := (m.small.of_isClosed_subset cl sub).exists_isMaxOn
    ⟨y,yes⟩ ((m.ratio_cont x).mono sub)
  refine ⟨z,hz,?_,eq⟩
  intro u hu ne e
  obtain ⟨w,hw,a,_,b⟩ := m.translate hu hx hz
  rw [e,← a,mul_comm] at b
  have ok : w ∈ s := by
    refine ⟨hw,le_antisymm (triangle (m.safe hx) (m.safe hy) (m.safe hw)) ?_⟩
    rw [b,eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (triangle (m.safe hy) (m.safe hz) (m.safe hw))
      (positive (m.safe hx) (m.safe hy)).le
  have gap : ratio x z < ratio x w := by
    rw [b,a]
    exact lt_mul_of_one_lt_right (positive (m.safe hx) (m.safe hz)) (m.incomparable hu hx ne)
  exact (not_le.mpr gap) (top ok)

theorem initial (hx : x ∈ m.hull) (hz : z ∈ m.hull) (a : m.First x z) (n : ℕ) :
    m.First (m.f^[n] x) (m.f^[n] z) := by
  intro u hu ne eq
  obtain ⟨v,hv,rfl⟩ := m.onto hu n
  rw [m.iso hv hz,m.iso hv hx,m.iso hx hz] at eq
  exact a v hv (fun h => ne (congrArg _ h)) eq

noncomputable def mark (x : V) : Bool := by
  classical
  exact decide (∃ z ∈ m.hull, m.First x z ∧ ratio x z = x 0 / z 0)

theorem signal (hx : x ∈ m.hull) (hy : y ∈ m.hull) (hz : z ∈ m.hull)
    (ne : x ≠ y) (a : m.First x z) (e : ratio x z = ratio x y * ratio y z)
    (h : ratio x z = x 0 / z 0) : m.mark x = true ∧ m.mark y = false := by
  classical
  unfold mark
  constructor
  · exact decide_eq_true ⟨z,hz,a,h⟩
  apply decide_eq_false
  rintro ⟨w,hw,b,t⟩
  exact b x hx ne (chained (m.safe hx) (m.safe hy) (m.safe hw) _
    (split_hit (m.safe hx) (m.safe hy) (m.safe hz) _ e h) t)

theorem separate (hx : x ∈ m.hull) (hy : y ∈ m.hull) (ne : x ≠ y) :
    ∃ z ∈ m.hull, ∀ n, ratio (m.f^[n] x) (m.f^[n] z) =
      (m.f^[n] x) 0 / (m.f^[n] z) 0 →
      m.mark (m.f^[n] x) = true ∧ m.mark (m.f^[n] y) = false := by
  obtain ⟨z,hz,a,e⟩ := m.extend hx hy
  refine ⟨z,hz,fun n h => m.signal (m.invariant hx n) (m.invariant hy n)
    (m.invariant hz n) (fun g => ne (m.cancel hx hy n g)) (m.initial hx hz a n) ?_ h⟩
  rw [m.iso hx hz,m.iso hx hy,m.iso hy hz,e]

#print axioms separate
end DoubleSix.Orbit.Motion
