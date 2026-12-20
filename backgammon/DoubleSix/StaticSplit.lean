import DoubleSix.StaticDice
import DoubleSix.DanceGap

/-! Split off exactly the empty checker turns at every full position.
The moving-roll contribution is unconditional, and can be zero. -/
namespace DoubleSix.PassBlock
open Rules Full Arena Unlimited
open Executable (terms)
open Bear (rolls sum_mono)
noncomputable section

def turn (b : Position) : Position := ⟨b.val.swap,valid_swap b.property.1,
  fun x y => (b.property.2.1 y x).symm,fun h => b.property.2.2 h.symm⟩

theorem twice (b : Position) : turn (turn b) = b := rfl

def nextUp (s : Node) : Node := (turn s.1,!s.2.1,s.2.2)

def moved (j : Bool) (x : Node → ℝ) (s : Node) :=
  (rolls.map fun r => if idle s.1.val r then 0 else Dance.eval j x s r).sum/36

theorem idle_value (j : Bool) (x : Node → ℝ) (s : Node) (r : Roll) (h : idle s.1.val r) :
    Dance.eval j x s r = x (nextUp s) := by
  obtain ⟨m,eq⟩ := (all_actions (terms (unitRoll j)) s s.2.2 r (pay _ x)).1
  have e : m.val.2.swap = s.1.val.swap :=
    congrArg (fun z : Result => z.2.swap) (empty m.property h)
  have a : ¬ finished m.val.2.swap := by rw [e]; exact (turn s.1).property.2.2
  refine eq.trans ?_
  simp only [next,dif_neg a,pay,Sum.elim_inr,nextUp]
  congr 2
  exact Subtype.ext e

theorem separated (j : Bool) (x : Node → ℝ) (s : Node) :
    R j x s = moved j x s + weight s.1.val*x (nextUp s) := by
  let f := Dance.eval j x s
  let u := idle s.1.val
  let g (d : Roll) := if u d then 0 else f d
  have a (l : List Roll) :
      (l.map f).sum = (l.map g).sum + ((l.filter u).length:ℝ)*x (nextUp s) := by
    induction l with
    | nil => simp
    | cons d l ih =>
      cases h : u d
      · simp only [List.map_cons,List.sum_cons,ih,g,h,Bool.false_eq_true,if_false,
          List.filter_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
        ring
      have w : f d=x (nextUp s) := idle_value j x s d h
      simp only [List.map_cons,List.sum_cons,ih,g,h,w,if_true,
        List.filter_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
  have u36 : (rolls.filter u).length=(count s.1.val)^2 := plays s.1.val
  change (rolls.map f).sum/36 = (rolls.map g).sum/36 + _
  rw [a,u36,weight,Nat.cast_pow]
  ring

theorem moves_mono (j : Bool) {x y : Node → ℝ} (h : x ≤ y) (s : Node) :
    moved j x s ≤ moved j y s := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_mono
  intro r _
  split
  · exact le_rfl
  apply monotone_fold
  intro l
  unfold pay
  cases l.target with
  | inl => exact le_rfl
  | inr t => exact h t

#print axioms separated
#print axioms moves_mono
end
end DoubleSix.PassBlock
