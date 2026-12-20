import DoubleSix.Escape
import DoubleSix.Input

/-! A necessary test for any board just after a checker turn.
The mover in that turn is now in the second coordinate. -/
namespace DoubleSix.Rules

def previous (b : Board) := 25 ∈ b.2 →
  ∃ d, 1 ≤ d ∧ d ≤ 6 ∧ (2 ≤ b.1.count d ∨ 25-d ∈ b.2)

theorem last_entry {b z : Board} {ds : List Nat} {tr : Path}
    (p : Prefix b ds tr z) (used : 0 < tr.length) (bar : 25 ∈ z.1) :
    ∃ d, 1 ≤ d ∧ d ≤ 6 ∧ 25-d ∈ z.1 := by
  induction p with
  | nil => contradiction
  | @more b d s ds tr z a p ih =>
    by_cases e : 0 < tr.length
    · exact ih e bar
    obtain rfl : tr = [] := List.length_eq_zero_iff.mp (by omega)
    cases p
    have entry := a.2.2.2.2.2.1 (entry_previous a bar)
    subst s
    exact ⟨d,a.1,a.2.1,List.mem_cons_self⟩

theorem after_turn {b : Board} {d e : Nat} {r : Result}
    (die : 1 ≤ d ∧ d ≤ 6) (h : r ∈ moves b d e) : previous r.2.swap := by
  rcases r with ⟨tr,z⟩
  obtain ⟨ds,_,p⟩ := ((moves_iff _ _ _ _).mp h).1
  change Prefix b ds tr z at p
  intro bar
  change 25 ∈ z.1 at bar
  by_cases m : 0 < tr.length
  · obtain ⟨k,l,u,t⟩ := last_entry p m bar
    exact ⟨k,l,u,.inr t⟩
  obtain rfl : tr = [] := List.length_eq_zero_iff.mp (by omega)
  cases p
  refine ⟨d,die.1,die.2,.inl ?_⟩
  apply Classical.byContradiction
  intro v
  change ¬ 2 ≤ b.2.count d at v
  have a : Allows b d 25 := by
    refine ⟨die.1,die.2,bar,by decide,Nat.le_refl _,fun _ => rfl,?_⟩
    rw [if_pos (by omega),show 25-(25-d)=d by omega]
    omega
  exact m (must_play h a)

theorem opening_previous : previous (DoubleSix.Money.start,DoubleSix.Money.start) :=
  fun h => False.elim ((by decide : 25 ∉ DoubleSix.Money.start) h)

#print axioms after_turn
#print axioms opening_previous
end DoubleSix.Rules
