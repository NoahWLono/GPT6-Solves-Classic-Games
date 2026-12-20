import DoubleSix.LoneForced

/-! Sharpness. Two actual boards supply the necessary inequalities. -/
namespace DoubleSix.Lone
noncomputable section
open DoubleSix.Rules DoubleSix.Full DoubleSix.Arena
open DoubleSix.Last (board pad)
open DoubleSix.Bear (rolls)

variable {a b : ℝ} {r : Terms Unit}

theorem witnesses (law : WinLaw r a b) (win : Optimal r) : Cone a b := by
  constructor
  · have cmp := necessary law win (x:=13) (y:=13) (d:=(1,6)) (by decide) (by decide)
      ⟨[(1,13),(6,12)],6,25⟩ (by decide +kernel)
    rw [reward_eq,reward_eq] at cmp
    change -equity a b 25 6 ≤ -equity a b 13 6 at cmp
    rw [← margin a b (by decide)]
    exact sub_nonneg.mpr (neg_le_neg_iff.mp cmp)
  have cmp := necessary law win (x:=10) (y:=17) (d:=(2,1)) (by decide) (by decide)
    ⟨[(1,10),(2,9)],7,17⟩ (by decide +kernel)
  rw [reward_eq,reward_eq] at cmp
  change -equity a b 17 7 ≤ -equity a b 25 7 at cmp
  rw [← margin a b (by decide)]
  exact sub_nonneg.mpr (neg_le_neg_iff.mp cmp)

theorem sharp (law : WinLaw r a b) : Optimal r ↔ Cone a b :=
  ⟨witnesses law,optimal law⟩

#print axioms sharp
end
end DoubleSix.Lone
