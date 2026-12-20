import DoubleSix.ExpStable

/-! A small reduction in the price of losses compensates for every
extra minimizing offer in the exponential game, even when the winning
chance at some position is arbitrarily small. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Transport DoubleSix.Boundary
noncomputable section
variable {h : ℕ} {A L M : ℝ} {c : Capped (h+2)}

structure Budget (A L M : ℝ) (h : ℕ) : Prop where
  live : 0 < h
  one : 1 ≤ A
  pos : 0 ≤ M
  ge : M ≤ L
  top : L ≤ 1
  gain : 2 ≤ A^(2^h:ℕ)
  cost : ∀ s : ℕ, 2^h ≤ s → 2*M^s ≤ L^s

theorem Budget.offer (w : Budget A L M h) (size : 2^h ≤ amount c)
    (hc : (decode c).exponent < h+2)
    (closed : (book h A M).canOffer false c = false) (b : Position) :
    roll (book h A M) (worth h A M) b true c ≤ max (L^amount c)
      (roll (book h A M) (worth h A M) b true (accept true c)) := by
  have own := tick (p:=true) hc
  have off : (book h A M).canOffer true (accept true c) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have no := ((allowed _ _ _ _ _ _ _).mp yes).2.1
    simp [owns,own.2] at no
  have z := pow_nonneg (w.pos.trans w.ge) (amount c)
  have cmp := quietPair (x:=scale 2 (by norm_num)) (y:=shift (L^amount c))
    (i:=0) (j:=0) (by simp [z]) closed off (by
      intro side loser
      rw [Boundary.scaled,shift_eval,book,paid,paid,own.1,mul_assoc]
      let j := amount c * Cube.factor loser false Cube.center
      have large : amount c ≤ j := Nat.le_mul_of_pos_right _ (terminal loser).1
      cases side
      · have q := w.gain.trans (pow_le_pow_right₀ w.one (size.trans large))
        change 2*A^j ≤ A^(2*j)+L^amount c
        rw [mul_comm 2 j,pow_mul A j 2]
        linarith only [z,mul_le_mul_of_nonneg_right q (pow_nonneg (zero_le_one.trans w.one) j)]
      change 2*M^j ≤ M^(2*j)+L^amount c
      exact (w.cost j (size.trans large)).trans ((pow_le_pow_of_le_one (w.pos.trans w.ge)
        w.top large).trans (le_add_of_nonneg_left (pow_nonneg w.pos _)))) b true
  have q := cmp.2
  rw [Boundary.scaled,shift_eval] at q
  unfold worth
  simp only [max_def]
  split <;> linarith

theorem Budget.quiet (w : Budget A L M h) :
    Compare (Coordinate.quiet (book h A M)) (Coordinate.quiet (extended h A L)) Eq unit unit := by
  constructor
  · intros
    exact ⟨rfl,rfl⟩
  · rintro c _ rfl p s
    rw [identity,identity]
    change (book h A M).win p c s ≤ (extended h A L).win p c s
    rw [book,extended,paid,paid]
    cases p
    · exact le_rfl
    exact pow_le_pow_left₀ w.pos w.ge _
  rintro c _ rfl yes
  exact Or.inr ⟨yes,le_rfl,rfl⟩

#print axioms Budget.offer
#print axioms Budget.quiet
end
end DoubleSix.Exponential
