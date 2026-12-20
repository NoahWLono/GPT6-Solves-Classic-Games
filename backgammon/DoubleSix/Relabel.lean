import DoubleSix.Rules

/-! Relabeling the checkers preserves whole legal turns. The paths record
only the die and source. Endpoints on either side can differ by permutation. -/
namespace DoubleSix.Rules

theorem Perm.refl (b : Board) : Perm b b := ⟨List.Perm.refl _,List.Perm.refl _⟩
theorem Perm.symm {b c} (h : Perm b c) : Perm c b := ⟨h.1.symm,h.2.symm⟩
theorem Perm.swap {b c} (h : Perm b c) : Perm b.swap c.swap := ⟨h.2,h.1⟩
theorem Perm.trans {a b c} (h : Perm a b) (g : Perm b c) : Perm a c :=
  ⟨h.1.trans g.1,h.2.trans g.2⟩

theorem change_prefix {b c ds tr z} (h : Perm b c) (u : Prefix b ds tr z) :
    ∃ w, Prefix c ds tr w ∧ Perm z w := by
  induction u generalizing c with
  | nil => exact ⟨c,.nil _ _,h⟩
  | @more a d p ds tr z legal _ ih =>
    obtain ⟨w,g,v⟩ := ih (step_perm h d p)
    exact ⟨w,.more ((allows_perm h d p).mp legal) g,v⟩

theorem change_candidate {b c d e tr z} (h : Perm b c) (u : candidate b d e (tr,z)) :
    ∃ w, candidate c d e (tr,w) ∧ Perm z w := by
  obtain ⟨ds,m,g⟩ := u
  obtain ⟨w,ok,v⟩ := change_prefix h g
  exact ⟨w,⟨ds,m,ok⟩,v⟩

theorem change_turn {b c d e tr z} (h : Perm b c) (u : (tr,z) ∈ moves b d e) :
    ∃ w, (tr,w) ∈ moves c d e ∧ Perm z w := by
  obtain ⟨act,opt⟩ := (moves_iff _ _ _ _).mp u
  obtain ⟨w,ok,v⟩ := change_candidate h act
  refine ⟨w,(moves_iff _ _ _ _).mpr ⟨ok,?_⟩,v⟩
  rintro ⟨tr',z'⟩ legal
  obtain ⟨z'',ok',_⟩ := change_candidate h.symm legal
  exact opt (tr',z'') ok'

theorem prefix_length {b ds tr z} (h : Prefix b ds tr z) : tr.length ≤ ds.length := by
  induction h with
  | nil => simp
  | more _ _ ih => simpa using ih

theorem maximal {b d e ds tr z} (m : ds ∈ orders d e) (h : Prefix b ds tr z)
    (full : tr.length=ds.length) : (tr,z) ∈ moves b d e := by
  have size (xs) (hx : xs ∈ orders d e) : xs.length = if d=e then 4 else 2 := by
    by_cases eq : d=e
    · simp [orders,eq] at hx; rw [hx,if_pos eq]; rfl
    · simp [orders,eq] at hx; rw [if_neg eq]; rcases hx with rfl|rfl <;> rfl
  refine (moves_iff _ _ _ _).mpr ⟨⟨ds,m,h⟩,?_⟩
  rintro ⟨t,w⟩ ⟨us,hu,g⟩
  have sz := size ds m
  have su := size us hu
  have le : t.length ≤ us.length := prefix_length g
  change noWorse tr t
  unfold noWorse
  have same := su.trans sz.symm
  split at sz <;> omega

#print axioms change_turn
end DoubleSix.Rules
