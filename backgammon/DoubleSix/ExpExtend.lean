import DoubleSix.ExpLarge

/-! The minimizer's last offers have no effect. The same price can
thus be used on both sides of a local comparison with a long match. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Transport DoubleSix.Boundary
noncomputable section

variable {h : ℕ} {A L : ℝ}

theorem Big.fixed (big : Big A h) (positive : 0 ≤ L) (top : L ≤ 1) :
    T _ (game (extended h A L)) (worth h A L) = worth h A L := by
  funext s
  obtain ⟨b,p,c⟩ := s
  have old : T _ (game (book h A L)) (worth h A L) (b,p,c) = worth h A L (b,p,c) :=
    congrFun (equation _ (game (book h A L))) _
  rw [formula] at old ⊢
  cases p
  · exact old
  by_cases was : (book h A L).canOffer true c = true
  · obtain ⟨hc,own,room⟩ := (allowed _ _ _ _ _ _ _).mp was
    have yes : (extended h A L).canOffer true c = true :=
      (allowed _ _ _ _ _ _ _).mpr ⟨hc,own,
        (show amount c < 2^h from room).trans_le (price_le (show h ≤ h+2 by omega))⟩
    rw [if_pos was] at old
    rw [if_pos yes]
    exact old
  rw [if_neg was] at old
  by_cases now : (extended h A L).canOffer true c = true
  · rw [if_pos now,if_pos rfl]
    obtain ⟨hc,own,_⟩ := (allowed _ _ _ _ _ _ _).mp now
    have size : 2^h ≤ amount c := le_of_not_gt fun small =>
      was ((allowed _ _ _ _ _ _ _).mpr ⟨hc,own,small⟩)
    have offA : (book h A L).canOffer false c = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have left := ((allowed _ _ _ _ _ _ _).mp yes).2.1
      have real := right_owner left ((price_lt big.live).trans_le size)
      simp [owns,real] at own
    have offB := Bool.eq_false_iff.mpr was
    have d := big.decline positive top size hc offA offB b
    exact (min_eq_left (old.le.trans d)).trans old
  rw [if_neg now]
  exact old

theorem Big.same (big : Big A h) (positive : 0 ≤ L) (top : L ≤ 1) :
    value _ (game (extended h A L)) = worth h A L :=
  (values _).unique (equation _ _) (big.fixed positive top)

theorem Big.opening (big : Big A h) (positive : 0 ≤ L) (top : L ≤ 1) :
    openingValue (extended h A L) = J h A L := by
  unfold J openingValue
  have eq : Full.first (extended h A L) = Full.first (book h A L) := by
    funext z
    unfold Full.first
    rw [big.same positive top]
    rfl
  rw [eq]

#print axioms Big.opening
end
end DoubleSix.Exponential
