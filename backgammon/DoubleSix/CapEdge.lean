import DoubleSix.CapPartners

/-! For every fixed positive cube exponent, the projection of the
passing prices onto the win base is the same open interval. -/
namespace DoubleSix.CapRate
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt DoubleSix.Exponential
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Boundary DoubleSix.Series
noncomputable section
variable {k : ℕ} {A L t : ℝ}

structure Test (k : ℕ) (A L : ℝ) : Prop where
  gain : 1 < A
  loss : 0 < L
  small : L ≤ 1
  proof : Jc k A L ≤ 1

theorem floorPrice (hk : 0 < k) (one : 1 ≤ A) (pl : 0 ≤ L) (up : L ≤ 1) (u : Units)
    (won : ∀ i, 0 < i → u.eval (A^i) ≤ A^i)
    (lost : u.eval 0 ≤ L^Heat.D k) :
    u.eval (Series.price H A) ≤ Jc k A L := by
  let w := fun j : ℕ => A^j
  let relation := fun (v : Units) (c : Capped 1) (d : Capped k) =>
    v=u ∧ Boundary.stake c ≤ amount d
  have cmp : Duplex (terms w) (matchGame k A L) relation unit := by
    constructor
    · intro v
      constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · rintro c d ⟨rfl,le⟩ p s
        rw [identity]
        change _ ≤ prize A L p (Cube.stake (decode d)*Cube.factor s false (decode d))
        rw [award_points]
        cases p
        · exact (won (points c s) (pts _ _).1).trans
            (pow_le_pow_right₀ one (Nat.mul_le_mul_right _ le))
        exact lost.trans (pow_le_pow_of_le_one pl up (payout d s (amount_le _)).2)
      rintro c d ⟨rfl,_⟩ off
      change (terms w).canOffer false c = true at off
      obtain rfl : c=none := by simpa [terms] using off
      by_cases small : amount d ≤ 1
      · obtain rfl := oneStake small
        refine Or.inr ⟨?_,?_,rfl,?_⟩
        · exact (offer k A L false none).mpr ⟨hk,Or.inl rfl⟩
        · rw [identity]
          exact won 1 Nat.one_pos
        change 2 ≤ amount (accept false (none : Capped k))
        rw [(tick (show (decode (none : Capped k)).exponent < k from hk)).1]
        exact le_rfl
      exact Or.inl ⟨rfl,show 2 ≤ amount d by omega⟩
    rintro v c d ⟨rfl,le⟩ off
    have step := (tick (p:=true) ((offer _ _ _ _ _).mp off).1).1
    exact ⟨_,⟨rfl,le.trans (show amount d ≤ amount (accept true d) by omega)⟩,
      fun _ => le_max_right _ _⟩
  have g := cmp.opening (u:=u) (i:=0) (j:=u.eval 0)
    (by rintro v c d ⟨rfl,_⟩; rw [identity]) ⟨rfl,le_rfl⟩
  rw [identity] at g
  exact g

theorem Test.below (ok : Test k A L) (hk : 0 < k) (rt : Root H t) : A < t := by
  let d := L^Heat.D k / A
  have p := zero_lt_one.trans ok.gain
  have m : 0 < d := div_pos (pow_pos ok.loss _) p
  have cap : d ≤ 1 := (div_le_iff₀ p).mpr
    (by rw [one_mul]; exact (pow_le_one₀ ok.loss.le ok.small).trans ok.gain.le)
  let u : Units := ⟨1-d,d*A,sub_nonneg.mpr cap⟩
  have g := floorPrice hk ok.gain.le ok.loss.le ok.small u (by
    intro i ip
    change (1-d)*A^i+d*A ≤ A^i
    have a : A ≤ A^i := le_self_pow₀ ok.gain.le ip.ne'
    linarith only [mul_le_mul_of_nonneg_left a m.le]) (by
      change (1-d)*0+d*A ≤ _
      rw [mul_zero,zero_add,show d*A = L^Heat.D k from div_mul_cancel₀ _ p.ne'])
  by_contra! bad
  have q := law.raise (zero_le_one.trans rt.1) bad
  rw [rt.2,mul_one] at q
  have one : 1 ≤ Series.price H A := le_of_mul_le_mul_left (by simpa using (bad.trans q)) (zero_lt_one.trans_le rt.1)
  have v := (u.mono one).trans (g.trans ok.proof)
  change (1-d)*1+d*A ≤ 1 at v
  linarith only [v,mul_pos m (sub_pos.mpr ok.gain)]

theorem near (k : ℕ) (rt : Root H t) (one : 1 < A) (lt : A < t) :
    Test k A (1-A/t) := by
  have t0 := zero_lt_one.trans_le rt.1
  have a0 := zero_lt_one.trans one
  have pos : 0 < 1-A/t := sub_pos.mpr ((div_lt_iff₀ t0).mpr (by simpa using lt))
  have up := sub_le_self (1:ℝ) (div_nonneg a0.le t0.le)
  have p : Series.price H A ≤ A/t := by
    apply (le_div_iff₀ t0).mpr
    rw [mul_comm]
    simpa only [rt.2,mul_one] using law.raise a0.le lt.le
  refine ⟨one,pos,up,(less _ _ (Nat.zero_le k)).trans ?_⟩
  linarith only [p,smallJ (A:=A) pos.le up]

#print axioms Test.below
#print axioms near
end
end DoubleSix.CapRate
