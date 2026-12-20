import DoubleSix.Exchange

/-! Exchanging the permanent names also interchanges the two unrestricted
personal bounds. It forces antisymmetry if they agree. -/
namespace DoubleSix.Mirror
open DoubleSix.Unlimited DoubleSix.Exchange DoubleSix.Full DoubleSix.Arena
open DoubleSix.Executable (terms)

def flip (c : Rights) : Rights := c.map (!·)
noncomputable def reverse := reflect flip

variable (j : Bool)

theorem dual : Dual (terms (unitRoll j)) (terms (unitRoll j)) flip := by
  constructor
  · intros; rfl
  · intros; rfl
  · intros; simp [terms,unitRoll]
  · intro p c l
    cases p <;> cases c <;> simp [terms,unitRoll,flip,Cube.factor]

theorem rolled (x : Node → ℝ) : R j (reverse x) = reverse (R j x) :=
  operator (dual j) x

theorem commute (x : Node → ℝ) : F j (reverse x) = reverse (F j x) := by
  funext s
  rcases s with ⟨b,p,c⟩
  have eq : ∀ w : Node, R j (reverse x) w = -(R j x (w.1,!w.2.1,flip w.2.2)) :=
    congrFun (rolled j x)
  have a : reverse (F j x) (b,p,c) = -F j x (b,!p,flip c) := rfl
  rw [a]
  rcases c with _|q
  · cases p <;> simp [F,eq,mayOffer,flip,afterTake,← negative_max,← negative_min]
  · cases p <;> cases q <;> simp [F,eq,mayOffer,flip,afterTake,← negative_max,← negative_min]

theorem symmetric (x : Node → ℝ) (h : F j x = x)
    (u : ∀ y, F j y = y → y = x) : reverse x = x :=
  u _ (by rw [commute,h])

theorem bound (x : Node → ℝ)
    (u : ∀ y, F j y = y → y = x) :
    x ≤ (fun _ => 3) ∧ ∀ z, z ≤ (fun _ => 3) → z ≤ F j z → z ≤ x := by
  obtain ⟨_,y,e⟩ := normalized_extrema j
  rw [← u y e.highEq]
  refine ⟨e.ordered.2.2,?_⟩
  intro z zo mz
  apply ge_of_tendsto e.upper
  apply Filter.Eventually.of_forall
  intro n
  exact ((monotone j).monotone_iterate_of_le_map mz (Nat.zero_le n)).trans
    ((monotone j).iterate n zo)

#print axioms commute
#print axioms bound
end DoubleSix.Mirror
