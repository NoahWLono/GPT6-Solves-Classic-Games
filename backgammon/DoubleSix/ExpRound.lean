import DoubleSix.ExpStable

/-! Round a successful pair down in the win coordinate. This also
permits lifting an arbitrarily small loss base to a fixed positive
floor. Every point prize is bounded by the same affine transform. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Boundary

variable {A L B M z : ℝ}

theorem Test.round (ok : Test A L) (pos : 0 ≤ z) (cap : z ≤ 1)
    (gain : 1 < B) (win : B ≤ z*A) (live : 0 < M) (small : M ≤ 1)
    (loss : M ≤ L ∨ M ≤ 1-z) : Test B M := by
  obtain ⟨h,good⟩ := ok.proof
  let price : Units := ⟨z,1-z,pos⟩
  have rem := sub_nonneg.mpr cap
  have pay (p i) (jp : 0 < i) (_ : i ≤ depth h) :
      unit.eval (prize B M p i) ≤ price.eval (prize A L p i) := by
    rw [identity]
    cases p
    · change B^i ≤ z*A^i+(1-z)
      refine (pow_le_pow_left₀ (zero_le_one.trans gain.le) win i).trans ?_
      rw [mul_pow]
      exact (mul_le_mul_of_nonneg_right (pow_le_of_le_one pos cap jp.ne')
        (pow_nonneg (zero_le_one.trans ok.gain.le) i)).trans (le_add_of_nonneg_right rem)
    change M^i ≤ z*L^i+(1-z)
    rcases loss with le|le
    · refine (pow_le_pow_left₀ live.le le i).trans ?_
      have e := mul_nonneg rem (sub_nonneg.mpr (pow_le_one₀ ok.loss.le ok.small (n:=i)))
      linarith only [e]
    exact ((pow_le_of_le_one live.le small jp.ne').trans le).trans
      (le_add_of_nonneg_left (mul_nonneg pos (pow_nonneg ok.loss.le _)))
  have rel := more (A:=B) (B:=A) (L:=M) (M:=L) (le_refl h)
  unfold book menu at rel
  have cmp := rel.opening (u:=unit) (v:=price) (i:=0) (j:=0)
    (by simp [price,Units.eval,unit,cap]) pay
  change unit.eval (J h B M) ≤ price.eval (J h A L) at cmp
  rw [identity] at cmp
  exact ⟨gain,live,small,h,cmp.trans ((price.mono good).trans (by simp [price,Units.eval]))⟩

#print axioms Test.round
end DoubleSix.Exponential
