import DoubleSix.CenterGame
import DoubleSix.CapMiddle

/-! Exact decomposition at the first accepted double of the ordinary
cap 2^(n+1). The pre-take continuation still uses centered scoring. -/
namespace DoubleSix.Center
open Arena Full Transport CapParity
open DoubleSix.Unlimited (Node)
noncomputable section
variable (j : Bool) (n : ℕ)

def center (s : State) : Node := (s.1,s.2.1,none)
def owned (s : State) : Node := (s.1,s.2.1,some (!s.2.1))

def start (s : State) := value _ (game (Full.money (n+1) j)) (s.1,s.2.1,none)
def paid (s : State) := fromOwned j (center s) (!s.2.1) n

theorem agreement (s : State) : start j n s = symmetric j n (center s) := by
  change _ = value _ (game (Full.money (n+1) j)) (s.1,s.2.1,none) / chips (k:=n+1) none
  rw [show chips (k:=n+1) none=1 by norm_num [chips,decode,Cube.stake,Cube.center],div_one]
  rfl

theorem rolls (b : Position) (p : Bool) :
    roll (Full.money (n+1) j) (value _ (game (Full.money (n+1) j))) b p none =
      wait j (start j n) (b,p,()) := by
  have h := scaled (Full.money (n+1) j) (terms j) (value _ (game (Full.money (n+1) j)))
    (start j n) b p none () (by norm_num : (0:ℝ) ≤ 1)
    (fun l => (one_mul _).symm) (fun b p => (one_mul _).symm)
  rw [one_mul] at h
  exact h

def firstTake (n : ℕ) (p : Bool) : Capped (n+1) := some (⟨0,by omega⟩,!p)

theorem accepts (p : Bool) :
    (Full.money (n+1) j).accepted p none = firstTake n p := by
  simp [Full.money,layer,accept,decode,Cube.center,firstTake]

theorem forced (p : Bool) : (Full.money (n+1) j).canOffer p (firstTake n p) = false := by
  cases p <;> simp [Full.money,layer,eligible,decode,firstTake]

theorem takes (b : Position) (p : Bool) :
    roll (Full.money (n+1) j) (value _ (game (Full.money (n+1) j))) b p
        ((Full.money (n+1) j).accepted p none) = 2*paid j n (b,p,()) := by
  rw [accepts]
  have t := congrFun (equation _ (game (Full.money (n+1) j))) (b,p,firstTake n p)
  rw [formula,forced,if_neg (by decide : false ≠ true)] at t
  rw [t]
  change _ = 2*(value _ (game (Full.money (n+1) j)) (b,p,firstTake n p)/chips (firstTake n p))
  rw [show chips (firstTake n p)=2 by norm_num [chips,decode,Cube.stake,firstTake]]
  ring

theorem cap_price : start j n = price j (paid j n) := by
  have fix : T (layout Unit) (before j (paid j n)) (start j n) = start j n := by
    funext s
    rcases s with ⟨b,p,⟨⟩⟩
    rw [eval,quote,← rolls,← takes]
    have r := congrFun (equation _ (game (Full.money (n+1) j))) (b,p,none)
    have can : (Full.money (n+1) j).canOffer p none = true := by
      simp [Full.money,layer,eligible,decode,Cube.center]
    rw [formula,if_pos can] at r
    cases p <;> simpa only [Full.money,layer,decode,Cube.center,Cube.stake,pow_zero,
      Nat.cast_one,if_true,Bool.false_eq_true,if_false,start] using r
  exact (Arena.unique _ _).unique fix (equation _ _)

#print axioms cap_price
end
end DoubleSix.Center
