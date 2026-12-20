import DoubleSix.Exponential

/-! When a large offer by player B is disabled, either A cannot
guarantee any chance of winning, or the rolling price is at least two.
In both cases B cannot improve by offering. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Transport DoubleSix.Boundary
noncomputable section

variable {h : ℕ} {A L : ℝ} {c : Capped (h+2)}
def worth (h : ℕ) (A L : ℝ) := value _ (game (book h A L))

theorem roll_closed (off : (book h A L).canOffer true c = false) (b : Position) :
    worth h A L (b,true,c) = roll (book h A L) (worth h A L) b true c := by
  have z := congrFun (equation _ (game (book h A L))) (b,true,c)
  rw [formula,off,if_neg (by decide)] at z
  exact z.symm

theorem whole (one : 1 ≤ A) (positive : 0 ≤ L)
    (closed : (book h A L).canOffer true c = false) (b : Position) :
    A^amount c * chanceA b ≤ worth h A L (b,true,c) := by
  have p := zero_le_one.trans one
  have pos := pow_nonneg p (amount c)
  have cmp := quietPair (r:=frozen) (c:=()) (x:=scale _ pos) (y:=unit)
    (i:=0) (j:=0) (by simp) rfl closed (by
      intro side loser
      rw [Boundary.scaled,identity,book,paid]
      cases side
      · simp only [frozen,prize,Bool.false_eq_true,if_false,mul_one]
        exact pow_le_pow_right₀ one (Nat.le_mul_of_pos_right _ (terminal loser).1)
      simp only [frozen,prize,if_true,mul_zero]
      exact pow_nonneg positive _) b true
  simpa only [Boundary.scaled,identity,chanceA,worth] using cmp.1

theorem chance (one : 1 ≤ A) (positive : 0 ≤ L) (top : L ≤ 1)
    (closed : (book h A L).canOffer false c = false) (b : Position) :
    worth h A L (b,true,c) ≤ A^(amount c*3)*chanceA b + L^amount c := by
  let y : Units := ⟨A^(amount c*3),L^amount c,pow_nonneg (zero_le_one.trans one) _⟩
  have cmp := quietPair (t:=frozen) (d:=()) (x:=unit) (y:=y)
    (i:=0) (j:=0) (by simp [y,Units.eval,unit,pow_nonneg positive]) closed rfl (by
      intro side loser
      rw [identity,book,paid]
      obtain ⟨lo,up⟩ := terminal loser
      cases side
      · change A^(amount c*Cube.factor loser false Cube.center) ≤ A^(amount c*3)*1+L^amount c
        rw [mul_one]
        exact (pow_le_pow_right₀ one (Nat.mul_le_mul_left _ up)).trans
          (le_add_of_nonneg_right (pow_nonneg positive _))
      change L^(amount c*Cube.factor loser false Cube.center) ≤ A^(amount c*3)*0+L^amount c
      rw [mul_zero,zero_add]
      exact pow_le_pow_of_le_one positive top (Nat.le_mul_of_pos_right _ lo)) b true
  have z := cmp.1
  rw [identity] at z
  exact z

theorem twice (one : 1 ≤ A) (positive : 0 ≤ L) (top : L ≤ 1)
    (large : 2 ≤ A^amount c) (hc : (decode c).exponent < h+2)
    (closed : (book h A L).canOffer false c = false) (b : Position) :
    2 * roll (book h A L) (worth h A L) b true c ≤
      roll (book h A L) (worth h A L) b true (accept true c) + 2 := by
  have own := tick (p:=true) hc
  have off : (book h A L).canOffer true (accept true c) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have no := ((allowed _ _ _ _ _ _ _).mp yes).2.1
    simp [owns,own.2] at no
  have cmp := quietPair (x:=scale 2 (by norm_num)) (y:=shift 2)
    (i:=0) (j:=0) (by norm_num) closed off (by
      intro side loser
      rw [Boundary.scaled,shift_eval,book,paid,paid,own.1,mul_assoc]
      let j := amount c * Cube.factor loser false Cube.center
      cases side
      · have q : 2 ≤ A^j :=
          large.trans (pow_le_pow_right₀ one (Nat.le_mul_of_pos_right _ (terminal loser).1))
        change 2*A^j ≤ A^(2*j)+2
        rw [mul_comm 2 j,pow_mul A j 2]
        linarith only [mul_le_mul_of_nonneg_right q (pow_nonneg (zero_le_one.trans one) j)]
      change 2*L^j ≤ L^(2*j)+2
      linarith only [pow_le_one₀ positive top (n:=j),pow_nonneg positive (2*j)]) b true
  simpa only [Boundary.scaled,shift_eval,worth] using cmp.2

theorem Big.decline (big : Big A h) (positive : 0 ≤ L) (top : L ≤ 1)
    (size : 2^h ≤ amount c) (hc : (decode c).exponent < h+2)
    (offA : (book h A L).canOffer false c = false)
    (offB : (book h A L).canOffer true c = false) (b : Position) :
    worth h A L (b,true,c) ≤ max (L^amount c)
      (roll (book h A L) (worth h A L) b true (accept true c)) := by
  by_cases may : 0 < chanceA b
  · have up := pow_le_pow_right₀ big.up size
    have pay := (big.guarantee b may).trans (mul_le_mul_of_nonneg_right up may.le)
    have v := twice big.up positive top (big.large.trans up) hc offA b
    rw [← roll_closed offB] at v
    exact le_max_of_le_right (by linarith only [v,pay,whole big.up positive offB b])
  exact le_max_of_le_left ((chance big.up positive top offA b).trans
    (add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos
      (pow_nonneg (zero_le_one.trans big.up) _) (le_of_not_gt may))))

#print axioms Big.decline
end
end DoubleSix.Exponential
