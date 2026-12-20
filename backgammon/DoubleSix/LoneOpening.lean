import DoubleSix.LoneDistribution
import DoubleSix.Fair

/-! A fresh 24 against 24 toss in the one-active-checker model.
The signed components cancel in opposite opening rolls. Calculate
the common probability of the high award under the global rule. -/
namespace DoubleSix.Lone.Toss
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules
open DoubleSix.Bear (rolls)
noncomputable section

def start (r : Roll) : State Unit :=
  (atBoard (x:=24) (y:=24) (by decide),decide (r.1 < r.2),())

def firstPay (p : Schedule) (r : Roll) : ℝ :=
  fold (pay _ (value _ (game p.terms))) (choices p.terms (start r) () r)

def opening (p : Schedule) := (Cube.opening.map (firstPay p)).sum / 30

def high (d : Roll) := highNext LoneHigh.table (choice 24 24 d)
def count := (Cube.opening.map high).sum
def capacity := 30*LoneHigh.table.scale
def chance := (count:ℝ)/capacity

theorem sizes : 0 < count ∧ count < capacity := by decide +kernel

theorem proper : 0 < chance ∧ chance < 1 := by
  have p : (0:ℝ) < count := Nat.cast_pos.mpr sizes.1
  have q : (count:ℝ) < capacity := by exact_mod_cast sizes.2
  exact ⟨div_pos p (p.trans q),(div_lt_one (p.trans q)).mpr q⟩

theorem rolls_ok : ∀ d ∈ Cube.opening, d ∈ rolls := by decide +kernel

theorem symmetry : ∀ d ∈ Cube.opening,
    (choice 24 24 d).x = (choice 24 24 d.swap).x ∧
    (choice 24 24 d).y = (choice 24 24 d.swap).y := by decide +kernel

def signedPart (g : Bundle) (d : Roll) :=
  sign (start d).2.1 * reward g.a g.b (choice 24 24 d)

theorem fair (g : Bundle) : (Cube.opening.map (signedPart g)).sum = 0 := by
  have e (d : Roll) (hd : d ∈ Cube.opening) :
      signedPart g d = -signedPart g d.swap := by
    have ne := Exchange.distinct d hd
    have eq := symmetry d hd
    have c : decide (d.swap.1 < d.swap.2) = !decide (d.1 < d.2) := by
      change decide (d.2 < d.1) = !decide (d.1 < d.2)
      by_cases lt : d.1 < d.2
      · simp [lt,not_lt.mpr lt.le]
      · simp [lt,show d.2 < d.1 by omega]
    simp only [signedPart,start,c,reward,earn,after,eq.1,eq.2]
    cases decide (d.1 < d.2) <;> simp [sign]
  have same := (Exchange.opening_swap.map (signedPart g)).sum_eq
  rw [List.map_map] at same
  have u := Exchange.sum_neg Cube.opening (signedPart g) (signedPart g ∘ Prod.swap) e
  rw [same] at u
  linarith

theorem total (g : Bundle) (l : List Roll) :
    (l.map fun d => g.move (start d).2.1 (choice 24 24 d)).sum =
    l.length * g.shift + (l.map (signedPart g)).sum + g.c * ((l.map high).sum : Nat) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,List.map_cons,List.sum_cons,
      List.map_cons,List.sum_cons]
    push_cast
    unfold Bundle.move signedPart high
    ring

theorem value_open (p : Schedule) (h : p.model.Passes) :
    opening p = p.mid + p.bonus*chance := by
  have a (d) (hd : d ∈ Cube.opening) :
      firstPay p d = p.model.move (start d).2.1 (choice 24 24 d) :=
    Bundle.turn p.law h (Bundle.correct p.law h) rfl (by decide : live 24 24) (rolls_ok d hd)
  rw [opening,List.map_congr_left a,total,fair,Cube.opening_mass.2.1]
  change (((30:Nat):ℝ)*p.mid+0+p.bonus/LoneHigh.table.scale*count)/30 = _
  rw [chance,capacity,Nat.cast_mul,Nat.cast_ofNat]
  have l : (0:ℝ) < LoneHigh.table.scale := Nat.cast_pos.mpr LoneHigh.sound.1
  field_simp
  ring

#print axioms value_open
#print axioms proper
end
end DoubleSix.Lone.Toss
