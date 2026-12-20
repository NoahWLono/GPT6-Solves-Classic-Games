import DoubleSix.Money
import DoubleSix.Previous
import DoubleSix.Dance

/-! Reachability of symmetric bar examples. A legal static placement may
be impossible after any number of turns from the ordinary opening. -/
namespace DoubleSix.Rules
open DoubleSix.Money

def inside (s : Side) := ∃ q ∈ s, 19 ≤ q ∧ q ≤ 24
instance (s : Side) : Decidable (inside s) := by unfold inside; infer_instance

def bridge (b : Board) := 25 ∈ b.1 → 25 ∈ b.2 → inside b.1 ∨ inside b.2

theorem turn_bridge {b : Board} {d e : ℕ} {r : Result}
    (prior : bridge b) (h : r ∈ moves b d e) : bridge r.2.swap := by
  rcases r with ⟨tr,z⟩
  obtain ⟨ds,_,p⟩ := ((moves_iff _ _ _ _).mp h).1
  change Prefix b ds tr z at p
  intro them us
  change 25 ∈ z.1 at us
  by_cases used : 0 < tr.length
  · obtain ⟨i,l,u,t⟩ := last_entry p used us
    exact Or.inr ⟨25-i,t,by omega,by omega⟩
  obtain rfl : tr = [] := List.length_eq_zero_iff.mp (by omega)
  cases p
  exact (prior us them).symm

theorem reaches_bridge {b z : Board} (h : Reach b z) (prior : bridge b) : bridge z := by
  induction h with
  | refl => exact prior
  | step _ t _ ih => exact ih (turn_bridge prior t)

theorem opening_bridge {z : Board} (h : Reach (start,start) z) : bridge z :=
  reaches_bridge h fun m => False.elim ((by decide : 25 ∉ start) m)

theorem perm_bridge {b z : Board} (p : Perm b z) (h : bridge b) : bridge z := by
  intro l r
  rcases h (p.1.mem_iff.mpr l) (p.2.mem_iff.mpr r) with ⟨q,hq,u⟩|⟨q,hq,u⟩
  · exact Or.inl ⟨q,p.1.mem_iff.mp hq,u⟩
  · exact Or.inr ⟨q,p.2.mem_iff.mp hq,u⟩

theorem test_unreachable {z : Board} (p : Perm z DoubleSix.Dance.test.val) :
    ¬ Reach (start,start) z := by
  intro h
  have w := perm_bridge p (opening_bridge h)
  have q := DoubleSix.Dance.sample.bar
  have no : ¬ inside DoubleSix.Dance.side := by decide +kernel
  exact (w q q).elim no no

#print axioms opening_bridge
#print axioms test_unreachable
end DoubleSix.Rules
