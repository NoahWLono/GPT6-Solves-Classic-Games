import DoubleSix.ExpExtend

/-! Relate the two exponential prices to the post-Crawford operator.
A strict subcritical win base gives at least one admissible loss base.
A positive admissible loss base forces strict subcriticality. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt DoubleSix.Series
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Boundary
noncomputable section

variable {h k : ℕ} {A L t : ℝ}

def depth (h : ℕ) : ℕ := 2^(h+2)*3
theorem amount_le (c : Capped k) : amount c ≤ 2^k := price_le (bound c)
theorem oneStake {c : Capped k} (p : amount c ≤ 1) : c = none := by
  have e := from_price (show amount c < 2^1 by omega)
  rcases c with _|⟨i,z⟩
  · rfl
  simp [decode] at e

theorem smallJ (pl : 0 ≤ L) (up : L ≤ 1) :
    J 0 A L ≤ Series.price H A + L := by
  let w := fun j : ℕ => A^j
  have cmp : Twin (book 0 A L) (terms w) (fun c d => decode c=decode d) unit (shift L) := by
    constructor
    · constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · intro c d eq p s
        have a : amount c = Boundary.stake d := by
          rw [amount,eq]
          rcases d with _|⟨i,x⟩
          · rfl
          obtain rfl : i=0 := Fin.eq_zero _
          rfl
        rw [identity,shift_eval]
        change (menu 2 1 0 A L).win p c s ≤ _ + L
        rw [paid,a,← points]
        cases p
        · exact le_add_of_nonneg_right pl
        change L^points d s ≤ 0 + L
        rw [zero_add]
        exact pow_le_of_le_one pl up (Nat.ne_of_gt (pts _ _).1)
      intro c d eq yes
      have size : amount c < 2^1 := ((allowed 2 1 0 A L false c).mp yes).2.2
      have a : amount c=amount d := congrArg Cube.stake eq
      obtain rfl : c = none := oneStake (by omega)
      obtain rfl : d = none := oneStake (by omega)
      refine Or.inr ⟨rfl,?_,rfl⟩
      rw [identity,shift_eval]
      exact le_add_of_nonneg_right pl
    intro c d _ yes
    exact False.elim (Bool.false_ne_true yes)
  have g := cmp.opening (i:=0) (j:=0) (by simpa using pl) rfl
  rwa [identity,shift_eval] at g

theorem floorJ (one : 1 ≤ A) (pl : 0 ≤ L) (up : L ≤ 1) (u : Units)
    (won : ∀ i, 0 < i → u.eval (A^i) ≤ A^i)
    (lost : u.eval 0 ≤ L^depth h) :
    u.eval (Series.price H A) ≤ J h A L := by
  let w := fun j : ℕ => A^j
  let relation := fun (v : Units) (c : Capped 1) (d : Capped (h+2)) =>
    v=u ∧ Boundary.stake c ≤ amount d
  have cmp : Duplex (terms w) (book h A L) relation unit := by
    constructor
    · intro v
      constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · rintro c d ⟨rfl,le⟩ p s
        rw [identity]
        change _ ≤ (menu (h+2) (h+1) h A L).win p d s
        rw [paid]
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
        · exact (allowed (h+2) (h+1) h A L false none).mpr
            ⟨Nat.succ_pos _,Or.inl rfl,price_lt (Nat.succ_pos h)⟩
        · rw [identity]
          exact won 1 Nat.one_pos
        change 2 ≤ amount (accept false (none : Capped (h+2)))
        rw [(tick (show (decode (none : Capped (h+2))).exponent < h+2 from Nat.succ_pos _)).1]
        exact le_rfl
      exact Or.inl ⟨rfl,show 2 ≤ amount d by omega⟩
    rintro v c d ⟨rfl,le⟩ off
    have step := (tick (p:=true) ((allowed _ _ _ _ _ _ _).mp off).1).1
    exact ⟨_,⟨rfl,le.trans (show amount d ≤ amount (accept true d) by omega)⟩,
      fun _ => le_max_right _ _⟩
  have g := cmp.opening (u:=u) (i:=0) (j:=u.eval 0)
    (by rintro v c d ⟨rfl,_⟩; rw [identity]) ⟨rfl,le_rfl⟩
  rw [identity] at g
  exact g

theorem strict (one : 1 < A) (pl : 0 < L) (up : L ≤ 1) (cheap : J h A L ≤ 1) :
    Series.price H A < 1 := by
  let x := L^depth h / A
  have p := zero_lt_one.trans one
  have m : 0 < x := div_pos (pow_pos pl _) p
  have cap : x ≤ 1 := (div_le_iff₀ p).mpr
    (by rw [one_mul]; exact (pow_le_one₀ pl.le up).trans one.le)
  let u : Units := ⟨1-x,x*A,sub_nonneg.mpr cap⟩
  have g := floorJ (h:=h) one.le pl.le up u (by
    intro j jp
    change (1-x)*A^j+x*A ≤ A^j
    have a : A ≤ A^j := le_self_pow₀ one.le jp.ne'
    linarith only [mul_le_mul_of_nonneg_left a m.le]) (by
      change (1-x)*0+x*A ≤ _
      rw [mul_zero,zero_add,show x*A = L^depth h from div_mul_cancel₀ _ p.ne'])
  by_contra! bad
  have v := (u.mono bad).trans (g.trans cheap)
  change (1-x)*1+x*A ≤ 1 at v
  linarith only [v,mul_pos m (sub_pos.mpr one)]

#print axioms smallJ
#print axioms strict
end
end DoubleSix.Exponential
