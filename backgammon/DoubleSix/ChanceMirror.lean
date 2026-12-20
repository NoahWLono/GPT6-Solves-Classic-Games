import DoubleSix.ExpCard
import DoubleSix.Capacity
import DoubleSix.Symmetry

/-! At probability below one half, the same physical roller-frame
position cannot represent two different positive win probabilities,
even if the permanent names are different. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules
open DoubleSix.Coordinate
noncomputable section

def shifted : Terms Unit where
  canOffer _ _ := false
  accepted _ c := c
  pass _ _ := 0
  win p _ _ := if p then -1 else 0

theorem swap_pay : Exchange.Dual frozen shifted id := by
  constructor
  · intros;rfl
  · intros;rfl
  · intros;simp [frozen,shifted]
  intro p c l
  cases p <;> simp [frozen,shifted]

theorem offset (b : Position) (p : Bool) :
    probabilityOf (b,p,()) = value _ (game shifted) (b,p,()) + 1 := by
  let x : Units := ⟨1,0,zero_le_one⟩
  let y : Units := ⟨1,1,zero_le_one⟩
  have e : x.eval 1 ≤ y.eval 0 := by norm_num [x,y,Units.eval]
  have f : y.eval 0 ≤ x.eval 1 := by norm_num [x,y,Units.eval]
  have a := (quietPair (r:=frozen) (t:=shifted) (c:=()) (d:=()) e rfl rfl
    (by intro i l;cases i <;> norm_num [x,y,Units.eval,frozen,shifted]) b p).1
  have d := (quietPair (r:=shifted) (t:=frozen) (c:=()) (d:=()) f rfl rfl
    (by intro i l;cases i <;> norm_num [x,y,Units.eval,frozen,shifted]) b p).1
  simpa [x,y,Units.eval,probabilityOf] using le_antisymm a d

theorem chance_sum (b : Position) (p : Bool) :
    probabilityOf (b,p,()) + probabilityOf (b,!p,()) = 1 := by
  have e : probabilityOf (b,p,()) = -value _ (game shifted) (b,!p,()) :=
    congrFun (Exchange.value_dual swap_pay) (b,p,())
  rw [e,offset]
  ring

def placements : ℕ := 18528583971150433019

def physical (s : Spot) : Fin placements :=
  ⟨Static.rank 15 Static.table15 s.1.val,by
    unfold placements
    rw [← Static.static_total]
    exact (Static.forward Static.table15_ok s.1.property).1⟩

theorem no_collision {s t : Spot} (hs : probabilityOf s < 1/2) (ht : probabilityOf t < 1/2)
    (h : physical s=physical t) : probabilityOf s=probabilityOf t := by
  have u := Fin.ext_iff.mp h
  unfold physical at u
  change Static.rank 15 Static.table15 s.1.val = Static.rank 15 Static.table15 t.1.val at u
  have key := (Static.injective Static.table15_ok s.1.property t.1.property).mp u
  have inv : Symmetry.Invariant probabilityOf :=
    Symmetry.value_eq (r:=frozen) (by intro _ _ _ _ _;rfl)
  obtain ⟨a,p,⟨⟩⟩ := s
  obtain ⟨b,q,⟨⟩⟩ := t
  have eq := inv a b key p ()
  rw [eq] at hs ⊢
  by_cases e : p=q
  · rw [e]
  have c := chance_sum b p
  have ne : ∀ i j : Bool, i ≠ j → (!i)=j := by decide
  rw [ne p q e] at c
  linarith

#print axioms chance_sum
#print axioms no_collision
end
end DoubleSix.Exponential
