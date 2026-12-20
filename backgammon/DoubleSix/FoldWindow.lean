import DoubleSix.FoldCut

/-! Coverage of the reversed-pass test and slot reuse for doubles. -/
namespace DoubleSix.Fold
open DoubleSix.Rules
open DoubleSix.Bear (dice)

variable {b z : Board} {d : Nat} {tr : Path} {ds : List Nat}

/-- Only six tests are needed to detect a possible empty roll. -/
theorem possible_pass :
    (∃ d ∈ dice, stuck b d) ↔
      ∃ d ∈ dice, ∃ e ∈ dice, ([],b) ∈ moves b d e := by
  constructor
  · rintro ⟨d,hd,s⟩
    exact ⟨d,hd,d,hd,forced s⟩
  rintro ⟨d,hd,e,_,p⟩
  exact ⟨d,hd,pass_first ((moves_iff _ _ _ _).mp p) rfl⟩

theorem available (f : Prefix b ds tr z) : b.1.sum ≤ z.1.sum + ds.sum := by
  induction f with
  | nil => omega
  | @more b d p ds tr z a _ ih =>
    have w := Race.erase_sum id a.2.2.1
    simp at w
    simp only [applyStep,List.sum_cons] at ih ⊢
    omega

/-- After two successful steps, read only within the indicated pip window. -/
theorem suffix (f : Prefix b [d,d] tr z) (played : tr ≠ []) (clean : 25 ∉ z.2) :
    z.2 = b.2 ∧ z.1.sum < b.1.sum ∧ b.1.sum ≤ z.1.sum + 2*d := by
  obtain ⟨h,t⟩ := walk f clean
  have a := available f
  simp at a
  exact ⟨h,t.resolve_left (fun w => played w.1),by omega⟩

theorem distinct {i j cap : Nat} (h : i < j) (w : j < i + cap) :
    i % cap ≠ j % cap := by
  intro e
  have a := Nat.mod_add_div i cap
  have b' := Nat.mod_add_div j cap
  by_cases u : j/cap ≤ i/cap
  · have := Nat.mul_le_mul_left cap u
    omega
  have g := Nat.mul_le_mul_left cap (show i/cap + 1 ≤ j/cap by omega)
  rw [Nat.mul_add,Nat.mul_one] at g
  omega

/-- A pip-ordered enumeration has no slot conflict while the suffix
is still needed. The upper bound on the window population includes
the writing layer. -/
theorem reuse {i j start stop cap : Nat}
    (hi : start ≤ i) (hj : start ≤ j)
    (li : i < stop) (lj : j < stop) (room : stop ≤ start + cap)
    (same : i % cap = j % cap) : i = j := by
  by_cases a : i < j
  · exact (distinct a (by omega) same).elim
  by_cases u : j < i
  · exact (distinct u (by omega) same.symm).elim
  omega

#print axioms possible_pass
#print axioms suffix
#print axioms reuse
end DoubleSix.Fold
