import DoubleSix.CornerTurn

/-! Four ordered rolls and the live cube formula at each side. -/
namespace DoubleSix.Reduced.Corner
open DoubleSix.Cash
open Place
noncomputable section

def best (i p : Bool) (l r : ℝ) := if p=i then max l r else min l r

theorem commutes (i p : Bool) (l r : ℝ) : best i p l r = best i p r l := by
  unfold best
  split
  · exact max_comm _ _
  exact min_comm _ _

def edge (i : Bool) (x : Key → ℝ) (p b : Bool) (miss : Place) :=
  (signed i (signed p 1) + x (barOne,!p,!b) +
    2*best i p (x (barTwo,!p,!b)) (x (miss,!p,!b))) / 4

def price (i : Bool) (x : Key → ℝ) (p b : Bool) : Place → ℝ
| barOne => edge i x p b ace
| barTwo => edge i x p b deuce
| ace => signed i (signed p 1)
| deuce => (3*signed i (signed p 1)+x (deuce,!p,!b))/4

theorem computes (s : Place) (p b i : Bool) (x : Key → ℝ) :
    bell i x (roll s p b) = price i x p b s := by
  have ne : barTwo ≠ barOne := by decide
  have nn : (1:Roll) ≠ (2,2) := by decide
  cases s <;> by_cases t : p=i <;>
    norm_num [price,edge,roll,choose,menu,result,bell,draw,Prob.mix,
      best,t,ne,nn,Prod.mk.injEq,max_comm,min_comm] <;> ring

def equation (i : Bool) (x : Key → ℝ) (s : Place) (p b : Bool) :=
  if b then best i p (price i x p true s)
    (best i (!p) (signed i (signed p 1)) (2*price i x p false s))
  else price i x p false s

theorem formula (s : Place) (p b i : Bool) (x : Key → ℝ) :
    step turn i x (s,p,b) = equation i x s p b := by
  cases b <;> simp [step,turn,bell,computes,equation,best]

theorem unowned {i : Bool} {x : Key → ℝ} (h : step turn i x = x) (s : Place) (p : Bool) :
    price i x p false s = x (s,p,false) := by
  change equation i x s p false = _
  rw [← formula s p false i x, h]

theorem owned {i : Bool} {x : Key → ℝ} (h : step turn i x = x) (s : Place) (p : Bool) :
    best i p (price i x p true s)
      (best i (!p) (signed i (signed p 1)) (2*x (s,p,false))) = x (s,p,true) := by
  have e := formula s p true i x
  rw [h,equation,if_pos rfl,unowned h] at e
  exact e.symm

#print axioms formula
end
end DoubleSix.Reduced.Corner
