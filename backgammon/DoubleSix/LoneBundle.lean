import DoubleSix.LoneTilt

/-! Four-payoff policy evaluation using three checked harmonic
observables plus the constant function. The high event pays its
bonus regardless of who wins. -/
namespace DoubleSix.Lone
noncomputable section
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena
open DoubleSix.Last (board pad)
open DoubleSix.Bear (rolls)

structure Bundle where
  a : ℝ
  b : ℝ
  c : ℝ
  shift : ℝ

namespace Bundle
variable (g : Bundle) {x y : Nat}

def price (j : Bool) (x y : Nat) : ℝ :=
  g.shift + sign j * equity g.a g.b x y + g.c * code LoneHigh.table x y

def move (j : Bool) (u : Route) : ℝ :=
  g.shift + sign j * reward g.a g.b u + g.c * highNext LoneHigh.table u

def grid (s : State Unit) :=
  g.price s.2.1 (s.1.val.1.headD 0) (s.1.val.2.headD 0)

def award (j : Bool) (y : Nat) :=
  g.shift + sign j * purse g.a g.b y + (if 19 ≤ y then g.c * LoneHigh.table.scale else 0)

def Law (r : Terms Unit) :=
  (∀ j, r.canOffer j () = false) ∧ ∀ j y, 0<y → y≤25 → r.win j () (pad 14 y) = g.award j y

def Passes := Tilt g.a g.b g.c

theorem mean (j : Bool) (ok : live x y) :
    (rolls.map fun d => g.move j (choice x y d)).sum / 36 = g.price j x y := by
  let f : Roll → ℝ := fun d => sign j * reward g.a g.b (choice x y d)
  let h : Roll → Nat := fun d => highNext LoneHigh.table (choice x y d)
  have eq (l : List Roll) :
      (l.map fun d => g.move j (choice x y d)).sum =
      l.length * g.shift + (l.map f).sum + g.c * ((l.map h).sum : Nat) := by
    induction l with
    | nil => simp
    | cons d l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.map_cons,List.sum_cons,
        List.map_cons,List.sum_cons]
      push_cast
      unfold move f h
      ring
  have hs : (rolls.map h).sum = 36*code LoneHigh.table x y := LoneHigh.sound.2 x y ok
  have fs : (rolls.map f).sum / 36 = sign j * equity g.a g.b x y := average _ _ _ ok
  rw [eq,DoubleSix.Bear.mass.1,hs,price,← fs]
  push_cast
  ring

theorem move_eq (j : Bool) (u : Route) :
    g.move j u = if u.x=0 then g.award j u.y else g.price (!j) u.y u.x := by
  unfold move highNext award price
  rw [reward_eq]
  by_cases h : u.x=0
  · by_cases p : 19≤u.y <;> simp only [h,p,if_true,if_false,Nat.cast_zero,mul_zero]
  simp only [if_neg h]
  cases j <;> simp [sign]

theorem compare {u v : Route} {z y : Nat} (crit : Comparison z y)
    (hx : u.x=z) (hy : v.x=z) (sel : u.y=chosenY z y) (alt : v.y=rivalY z y) (j : Bool) :
    sign j * (g.move j u - g.move j v) =
      gap g.a g.b z y + sign j * g.c * variation z y := by
  rw [move_eq,move_eq,hx,hy,sel,alt,if_neg crit.1.ne',if_neg crit.1.ne',
    ← margin g.a g.b crit]
  unfold price variation
  cases j <;> simp only [Bool.not_false,Bool.not_true,sign,Bool.false_eq_true,if_false,if_true] <;>
    ring

theorem best (pass : g.Passes) (j : Bool) {u v : Route} (h : Preferred u v) :
    0 ≤ sign j * (g.move j u - g.move j v) := by
  rcases h with ⟨x',y'⟩|⟨hx,hy,hu,hv⟩|⟨z,w,crit,hx,hy,ord⟩
  · simp only [move_eq,x',y',sub_self,mul_zero,le_refl]
  · simp only [move_eq,hx,hy,award,purse,hu,hv,if_true,sub_self,mul_zero,le_refl]
  have sel : u.y=chosenY z w ∧ v.y=rivalY z w := by
    rcases ord with ⟨big,eq,eq'⟩|⟨small,eq,eq'⟩
    · simp only [chosenY,rivalY,if_pos big,eq,eq',and_self]
    simp only [chosenY,rivalY,if_neg (not_lt.mpr small),eq,eq',and_self]
  rw [g.compare crit hx hy sel.1 sel.2]
  exact (tilt_test _ _ _ _ _).mp (drift_le crit pass) j

#print axioms mean
#print axioms best
end Bundle
end
end DoubleSix.Lone
