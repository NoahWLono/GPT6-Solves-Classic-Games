import DoubleSix.SoftOffer

/-! The old value is a Bellman subsolution after adjusting the loss
awards. This comparison does not require an estimate on board count. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Transport DoubleSix.Boundary
noncomputable section
variable {h : ℕ} {A L M : ℝ}

theorem Budget.sub (w : Budget A L M h) :
    worth h A M ≤ T _ (game (extended h A L)) (worth h A M) := by
  let x := worth h A M
  have ord : Ordered Eq unit unit x x := by rintro _ _ rfl _ _; exact le_rfl
  have roll_le (c) (b) :
      roll (book h A M) x b true c ≤ roll (extended h A L) x b true c := by
    have z := w.quiet.rolls ord (c:=c) rfl b true
    rw [identity,identity] at z
    exact z
  rintro ⟨b,p,c⟩
  have old : T _ (game (book h A M)) x (b,p,c) = x (b,p,c) :=
    congrFun (equation _ (game (book h A M))) _
  change x (b,p,c) ≤ T _ (game (extended h A L)) x (b,p,c)
  rw [← old]
  cases p
  · have z := w.quiet.step ord (c:=c) rfl b false
    rw [identity,identity] at z
    exact z
  rw [formula,formula]
  by_cases was : (book h A M).canOffer true c = true
  · obtain ⟨hc,own,room⟩ := (allowed _ _ _ _ _ _ _).mp was
    have yes : (extended h A L).canOffer true c = true :=
      (allowed _ _ _ _ _ _ _).mpr ⟨hc,own,
        (show amount c < 2^h from room).trans_le (price_le (show h ≤ h+2 by omega))⟩
    rw [if_pos was,if_pos yes,if_pos rfl,if_pos rfl]
    exact min_le_min (roll_le c b)
      (max_le_max (show M^amount c ≤ L^amount c from pow_le_pow_left₀ w.pos w.ge _) (roll_le _ b))
  rw [if_neg was]
  by_cases now : (extended h A L).canOffer true c = true
  · rw [if_pos now,if_pos rfl]
    obtain ⟨hc,own,_⟩ := (allowed _ _ _ _ _ _ _).mp now
    have size : 2^h ≤ amount c := le_of_not_gt fun small =>
      was ((allowed _ _ _ _ _ _ _).mpr ⟨hc,own,small⟩)
    have offA : (book h A M).canOffer false c = false := by
      apply Bool.eq_false_iff.mpr
      intro yes
      have left := ((allowed _ _ _ _ _ _ _).mp yes).2.1
      have real := right_owner left ((price_lt w.live).trans_le size)
      simp [owns,real] at own
    exact le_min (roll_le c b) ((w.offer size hc offA b).trans
      (max_le_max le_rfl (roll_le (accept true c) b)))
  rw [if_neg now]
  exact roll_le c b

theorem Budget.opening (w : Budget A L M h) :
    J h A M ≤ openingValue (extended h A L) := by
  have cmp := (enclose _ (game (extended h A L)) _ _ w.sub (equation _ _).le).1
  have ord : Ordered Eq unit unit (worth h A M) (value _ (game (extended h A L))) := by
    rintro c _ rfl b p
    rw [identity,identity]
    exact cmp _
  unfold J openingValue
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Bear.sum_mono
  intro z _
  have a := w.quiet.choices ord (c:=none) rfl initial (decide (z.1 < z.2)) z
  rw [identity,identity] at a
  exact a

theorem extended_le {k : ℕ} (inc : h ≤ k) :
    openingValue (extended h A L) ≤ J k A L := by
  have rel := fewer (A:=A) (B:=A) (L:=L) (M:=L) inc
  unfold extended book menu at rel
  have v := rel.opening (u:=unit) (v:=unit) (i:=0) (j:=0) le_rfl (fun _ _ _ _ => le_rfl)
  rw [identity,identity] at v
  exact v

theorem Test.extended_le (ok : Test A L) (h : ℕ) : openingValue (extended h A L) ≤ 1 := by
  obtain ⟨k,pk⟩ := ok.proof
  exact (Exponential.extended_le (le_max_left h k)).trans
    ((antitone _ _ (le_max_right h k)).trans pk)

#print axioms Budget.sub
#print axioms Budget.opening
#print axioms Test.extended_le
end
end DoubleSix.Exponential
