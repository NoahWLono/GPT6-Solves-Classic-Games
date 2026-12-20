import DoubleSix.ElimToy

/-! An abstract two-roller game. Each roll ends the game in a single
for the roller with probability 1/4. With probability 3/4 it passes
the turn. Offers follow the ordinary cube rules. Prices use the first
player's signs and a multiplier on losses. -/
namespace DoubleSix.Coin
open DoubleSix.Piecewise DoubleSix.Eliminate

def bids (t x y a b c d : ℝ) : Prop :=
  a ≤ 1/4+3*y/4 ∧ b ≤ -t/4+3*x/4 ∧
  x ≤ max (1/4+3*b/4) (min 1 (2*a)) ∧
  y ≤ min (-t/4+3*a/4) (max (-t) (2*b)) ∧
  c ≤ max (1/4+3*d/4) (min 1 (2*a)) ∧
  d ≤ min (-t/4+3*c/4) (max (-t) (2*b))

def balances (t x y a b c d : ℝ) : Prop :=
  a = 1/4+3*y/4 ∧ b = -t/4+3*x/4 ∧
  x = max (1/4+3*b/4) (min 1 (2*a)) ∧
  y = min (-t/4+3*a/4) (max (-t) (2*b)) ∧
  c = max (1/4+3*d/4) (min 1 (2*a)) ∧
  d = min (-t/4+3*c/4) (max (-t) (2*b))

theorem exact_balance :
    balances (18/17) (4/17) (-3/17) (2/17) (-3/34) (4/17) (-3/17) := by
  norm_num [balances,max_def,min_def]

noncomputable def offerValue (t c d : ℝ) := (1-t+3*(c+d))/8

variable {t u y a b c d : ℝ}

theorem necessary (lo : 1 ≤ t) (h : bids t u y a b c d) (high : 1/7 < u) :
    u ≤ 1/2 + (3/2)*min ((3-4*t)/7) (-t/2+3*u/2) := by
  obtain ⟨ay,bx,xx,yy,_⟩ := h
  have paid : u ≤ 2*a := by
    rcases le_max_iff.mp xx with roll|pay
    · linarith only [lo,bx,roll,high]
    exact (le_min_iff.mp pay).2
  obtain ⟨left,right⟩ := le_min_iff.mp yy
  have p : y ≤ (3-4*t)/7 := by linarith only [left,ay]
  have q : y ≤ -t/2+3*u/2 := right.trans (max_le (by linarith only [lo,high])
      (by linarith only [bx]))
  linarith only [paid,ay,le_min p q]

theorem optimized (lo : 1 ≤ t) (hi : t ≤ 2) (h : bids t u y a b c d)
    (high : 1/7 < u) : t ≤ 18/17 := by
  let z : Bool → ℝ := fun k => if k then u else t
  have feasibleTest : feasible test z := by
    constructor
    · simp only [test,value,r,x,z,Bool.false_eq_true,if_false,if_true]
      push_cast
      rw [show (3:ℝ)/7+ -4/7*t=(3-4*t)/7 by ring,
        show (-1:ℝ)/2*t+3/2*u= -t/2+3*u/2 by ring]
      linarith only [necessary lo h high]
    intro k
    have cap := necessary lo h high
    have b := min_le_left ((3-4*t)/7) (-t/2+3*u/2)
    cases k <;> simp only [bounded,z,if_true,Bool.false_eq_true,if_false] <;>
      constructor <;> linarith only [lo,hi,high,cap,b]
  have p := (solves false [true] test (by decide) (by decide) feasibleTest).2
  change t ≤ (point false:ℝ) at p
  rw [computed.1] at p
  norm_num at p
  exact p

theorem jump (lo : 18/17 < t) (hi : t ≤ 2) (h : bids t u y a b c d) :
    offerValue t c d ≤ -9/112 := by
  have one : 1 ≤ t := by linarith only [lo]
  have small : u ≤ 1/7 :=
    le_of_not_gt (fun hu => not_le_of_gt lo (optimized one hi h hu))
  obtain ⟨ay,bx,_,yy,cc,dd⟩ := h
  have up : max (-t) (2*b) ≤ -2/7 :=
    max_le (by linarith only [one]) (by linarith only [one,small,bx])
  have yb := (le_min_iff.mp yy).2.trans up
  have db := (le_min_iff.mp dd).2.trans up
  have cb : c ≤ 1/14 :=
    cc.trans (max_le (by linarith only [db]) (min_le_of_right_le (by linarith only [ay,yb])))
  unfold offerValue
  linarith only [one,cb,db]

def possible (t : ℝ) : Prop :=
  1 ≤ t ∧ t ≤ 2 ∧ ∃ u y a b c d, bids t u y a b c d ∧ 0 ≤ offerValue t c d

theorem edge :
    bids (18/17) (4/17) (-3/17) (2/17) (-3/34) (4/17) (-3/17) ∧
      offerValue (18/17) (4/17) (-3/17) = 1/68 := by
  norm_num [bids,offerValue,le_max_iff,le_min_iff]

theorem sharp : IsGreatest {t | possible t} (18/17) := by
  constructor
  · exact ⟨by norm_num,by norm_num,_,_,_,_,_,_,edge.1,by rw [edge.2]; norm_num⟩
  rintro t ⟨_,hi,u,y,a,b,c,d,h,nonneg⟩
  by_contra! lo
  linarith only [nonneg,jump lo hi h]

#print axioms sharp
#print axioms jump
end DoubleSix.Coin
