import DoubleSix.Mark
import DoubleSix.BitCycle

namespace DoubleSix.Orbit
open Function
def back (i : Fin 6) : Fin 6 := ⟨i.val - 1,by omega⟩

/-- Entry zero is new. Entries one to five are the previous five values.
Only delays 1,2,3,4 and 6 can enter the new entry. -/
structure Delayed (m : Motion) : Prop where
  shift : ∀ x i, i ≠ 0 → m.f x i = x (back i)
  restricted : ∀ {x y}, x ∈ m.box → y ∈ m.box → ∀ c : ℝ, 0 ≤ c →
    (∀ i, i ≠ 4 → x i ≤ c * y i) → m.f x 0 ≤ c * m.f y 0

namespace Delayed
open BitCycle
variable {m : Motion} (g : Delayed m) {x y : V}

include g

theorem roll (hx : x ∈ m.box) (hy : y ∈ m.box) :
    ∃ i, i ≠ (4 : Fin 6) ∧ m.f x 0 / m.f y 0 ≤ x i / y i := by
  let s : Finset (Fin 6) := Finset.univ.erase 4
  have ne : s.Nonempty := ⟨0,by decide⟩
  obtain ⟨i,hi,e⟩ := Finset.exists_mem_eq_sup' ne (fun j => x j / y j)
  refine ⟨i,(Finset.mem_erase.mp hi).1,(div_le_iff₀ (m.inside (m.stay hy) 0)).mpr ?_⟩
  apply g.restricted hx hy _ (div_pos (m.inside hx i) (m.inside hy i)).le
  intro j hj
  apply (div_le_iff₀ (m.inside hy j)).mp
  rw [← e]
  exact Finset.le_sup' (fun k => x k / y k)
    (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)

/-- A second six-coordinate view omits the fifth lag and includes
the value two steps ahead. It still attains the full directed ratio. -/
theorem other (hx : x ∈ m.hull) (hy : y ∈ m.hull) :
    (∃ i, i ≠ (4 : Fin 6) ∧ ratio x y = x i / y i) ∨
    ratio (m.f^[2] x) (m.f^[2] y) = (m.f^[2] x) 0 / (m.f^[2] y) 0 := by
  obtain ⟨i,hi⟩ := hit (m.f^[2] x) (m.f^[2] y)
  by_cases a : i=0
  · exact Or.inr (a ▸ hi)
  left
  rw [m.iso hx hy 2] at hi
  change ratio x y = m.f (m.f x) i / m.f (m.f y) i at hi
  rw [g.shift _ _ a,g.shift _ _ a] at hi
  by_cases b : back i = 0
  · obtain ⟨j,hj,t⟩ := g.roll (m.subset hx) (m.subset hy)
    rw [b] at hi
    exact ⟨j,hj,le_antisymm (hi.le.trans t) (price _ _ _)⟩
  rw [g.shift _ _ b,g.shift _ _ b] at hi
  exact ⟨back (back i),by unfold back; simp only [ne_eq,Fin.ext_iff]; omega,hi⟩

theorem earlier (x : V) (i : Fin 6) (n : ℕ) (h : i.val ≤ n) :
    (m.f^[n] x) i = (m.f^[n-i.val] x) 0 := by
  induction n generalizing i with
  | zero =>
    have e : i = 0 := by omega
    rw [e]; rfl
  | succ n ih =>
    by_cases p : i=0
    · rw [p]; rfl
    rw [iterate_succ_apply',g.shift _ _ p,ih _ (by unfold back; simp; omega)]
    have e : n - (back i).val = n+1-i.val := by unfold back; simp; omega
    rw [e]

theorem project (hx : x ∈ m.hull) (hy : y ∈ m.hull) (i : Fin 6) (n : ℕ) (h : i.val ≤ n)
    (hit : ratio (m.f^[n] x) (m.f^[n] y) = (m.f^[n] x) i / (m.f^[n] y) i) :
    ratio (m.f^[n-i.val] x) (m.f^[n-i.val] y) =
      (m.f^[n-i.val] x) 0 / (m.f^[n-i.val] y) 0 := by
  rw [m.iso hx hy n,g.earlier x i n h,g.earlier y i n h] at hit
  rw [m.iso hx hy,hit]

theorem witnesses (hx : x ∈ m.hull) (hy : y ∈ m.hull) (ne : x ≠ y) :
    (∃ i : ℕ, i ≤ 5 ∧ (63:ℕ).testBit i = true ∧
        m.mark (m.f^[5-i] x) = true ∧ m.mark (m.f^[5-i] y) = false) ∧
    (∃ i : ℕ, i ≤ 7 ∧ (189:ℕ).testBit i = true ∧
        m.mark (m.f^[7-i] x) = true ∧ m.mark (m.f^[7-i] y) = false) := by
  obtain ⟨z,hz,w⟩ := m.separate hx hy ne
  constructor
  · obtain ⟨i,hi⟩ := hit (m.f^[5] x) (m.f^[5] z)
    exact ⟨i.val,by omega,(show ∀ i : Fin 6, (63:ℕ).testBit i.val = true by decide) i,
      w _ (g.project hx hz i 5 (by omega) hi)⟩
  rcases g.other (m.invariant hx 5) (m.invariant hz 5) with ⟨i,a,hi⟩|hi
  · refine ⟨i.val+2,by omega,(show ∀ i : Fin 6, i ≠ 4 →
        (189:ℕ).testBit (i.val+2) = true by decide) i a,?_⟩
    rw [show 7-(i.val+2) = 5-i.val by omega]
    exact w _ (g.project hx hz i 5 (by omega) hi)
  exact ⟨0,by decide,by decide,w 7 (by simpa only [← iterate_add_apply] using hi)⟩

end Delayed
end DoubleSix.Orbit
