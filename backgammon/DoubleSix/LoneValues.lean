import DoubleSix.LoneRank
import DoubleSix.Symmetry

/-! Interpret the two checked tables in real utilities. The choice is
an exact solution of all the Bellman inequalities on a closed cone.
Only two facets need to be tested, even for signed prizes. -/
namespace DoubleSix.Lone
noncomputable section
open DoubleSix.Rules
open DoubleSix.Bear (rolls)

def raw (t : Chart) (x y : Nat) : ℝ := (code t x y : ℝ) - 3*t.scale
def earn (t : Chart) (u : Route) : ℝ := 3*(t.scale : ℝ) - after t u
def equity (a b : ℝ) (x y : Nat) :=
  a * raw LoneLast.table x y + b * raw LoneFirst.table x y
def reward (a b : ℝ) (u : Route) :=
  a * earn LoneLast.table u + b * earn LoneFirst.table u
def purse (a b : ℝ) (y : Nat) :=
  a * LoneLast.table.scale + b * (if 19≤y then 3 else 2) * LoneFirst.table.scale

theorem roll_eq {t : Chart} (cert : Certified t) {x y : Nat} (ok : live x y) :
    (rolls.map fun r => earn t (choice x y r)).sum = 36 * raw t x y := by
  have add (l : List Roll) :
      (l.map fun r => earn t (choice x y r)).sum =
      l.length * (3*(t.scale : ℝ)) - ((l.map (best t x y)).sum : Nat) := by
    induction l with
    | nil => simp
    | cons r l ih =>
      rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.map_cons,List.sum_cons]
      push_cast
      unfold best earn
      ring
  rw [add,DoubleSix.Bear.mass.1]
  have h := congrArg Nat.cast (α := Nat) (β := ℝ) (cert.2 x y ok)
  push_cast at h ⊢
  unfold raw
  linarith

theorem linear (l : List Roll) (f g : Roll → ℝ) (a b : ℝ) :
    (l.map fun r => a*f r + b*g r).sum = a*(l.map f).sum + b*(l.map g).sum := by
  induction l with
  | nil => simp
  | cons r l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    ring

theorem average (a b sign : ℝ) {x y : Nat} (ok : live x y) :
    (rolls.map fun r => sign * reward a b (choice x y r)).sum / 36 =
    sign * equity a b x y := by
  have h := linear rolls (fun r => reward a b (choice x y r)) (fun _ => 0) sign 0
  simp only [zero_mul,add_zero] at h
  rw [h]
  unfold reward equity
  rw [linear rolls (fun r => earn LoneLast.table (choice x y r))
        (fun r => earn LoneFirst.table (choice x y r)),
    roll_eq LoneLast.sound ok,roll_eq LoneFirst.sound ok]
  ring

theorem reward_eq (a b : ℝ) (u : Route) :
    reward a b u = if u.x=0 then purse a b u.y else -equity a b u.y u.x := by
  unfold reward equity earn raw after purse
  by_cases endgame : u.x=0
  · have h : LoneLast.table.last = true := rfl
    have g : LoneFirst.table.last = false := rfl
    by_cases high : 19 ≤ u.y <;>
      simp only [endgame,if_true,prize,h,g,Bool.false_eq_true,if_false,high] <;>
      norm_num <;> ring
  simp only [if_neg endgame]
  ring

def gap (a b : ℝ) (z y : Nat) := a * single z y + b * ordinary z y
def Cone (a b : ℝ) := 0 ≤ gap a b 6 13 ∧ 0 ≤ gap a b 7 17

variable {a b : ℝ} {z y : Nat}

theorem supported (c : Comparison z y) (cone : Cone a b) : 0 ≤ gap a b z y := by
  obtain ⟨s,_,lo,hi⟩ := ranked c
  have sz : (0:ℝ) < single z y := by exact_mod_cast s
  rcases le_total 0 b with pos|neg
  · have lower : (ordinary 6 13 : ℝ) * single z y ≤ ordinary z y * (single 6 13 : ℝ) := by
      exact_mod_cast lo
    have base : (0:ℝ) < single 6 13 := by
      exact_mod_cast (ranked (z:=6) (y:=13) (by decide)).1
    apply nonneg_of_mul_nonneg_left _ base
    have prod := mul_nonneg cone.1 sz.le
    unfold gap at prod ⊢
    linarith only [prod,mul_le_mul_of_nonneg_left lower pos]
  have upper : (ordinary z y : ℝ) * single 7 17 ≤ ordinary 7 17 * (single z y : ℝ) := by
    exact_mod_cast hi
  have base : (0:ℝ) < single 7 17 := by
    exact_mod_cast (ranked (z:=7) (y:=17) (by decide)).1
  apply nonneg_of_mul_nonneg_left _ base
  have prod := mul_nonneg cone.2 sz.le
  unfold gap at prod ⊢
  linarith only [prod,mul_le_mul_of_nonpos_left upper neg]

theorem margin (a b : ℝ) (c : Comparison z y) :
    equity a b (rivalY z y) z - equity a b (chosenY z y) z = gap a b z y := by
  have s := Nat.lt_of_sub_pos (ranked c).1
  have o := Nat.lt_of_sub_pos (ranked c).2.1
  unfold equity raw gap single ordinary gain
  rw [Nat.cast_sub s.le,Nat.cast_sub o.le]
  ring

theorem secure {u v : Route} (cone : Cone a b) (h : Preferred u v) :
    reward a b v ≤ reward a b u := by
  rw [reward_eq,reward_eq]
  rcases h with ⟨hx,hy⟩|⟨x0,y0,hu,hv⟩|⟨z,w,c,hx,hy,ord⟩
  · rw [hx,hy]
  · simp only [x0,y0,purse,hu,hv,if_true,le_refl]
  have nz := Nat.ne_of_gt c.1
  have cmp := supported c cone
  rw [← margin a b c] at cmp
  rw [hx,hy,if_neg nz,if_neg nz,neg_le_neg_iff]
  rcases ord with ⟨big,eq,eq'⟩|⟨small,eq,eq'⟩
  · simpa only [chosenY,rivalY,if_pos big,eq,eq'] using sub_nonneg.mp cmp
  simpa only [chosenY,rivalY,if_neg (not_lt.mpr small),eq,eq'] using sub_nonneg.mp cmp

#print axioms average
#print axioms secure
end
end DoubleSix.Lone
