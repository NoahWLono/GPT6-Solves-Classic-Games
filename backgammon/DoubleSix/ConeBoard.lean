import DoubleSix.ConeRoll
import DoubleSix.ConePrices

/-! Only three ordered pairs of blocked-face counts can produce
multiple prices for a single physical board, fixing the moving-roll
data of any full real solution. -/
namespace DoubleSix.PassBlock
open Full Unlimited Rules
noncomputable section

def danger (b : Board) :=
  count b=5 ∧ (count b.swap=4 ∨ count b.swap=5) ∨ count b=4 ∧ count b.swap=5

variable {j : Bool} {x : Node → ℝ} {b : Position}
theorem possible (fx : F j x=x) (p : Branching (left j x b) (right j x b)) :
    25 ∈ b.val.1 ∧ 25 ∈ b.val.2 ∧ danger b.val := by
  have h := ok (j:=j) x b
  obtain ⟨a,d⟩ := advantages fx b
  have first : count b.val ≤ 5 := by
    by_contra! n
    have k : count b.val=6 := by have := at_most b.val;omega
    have z : (left j x b).m=0 := blocked k _ _
    exact (exit_positive h p a d).ne' z
  have second : count b.val.swap ≤ 5 := by
    by_contra! n
    have k : count (turn b).val=6 := by
      change count b.val.swap=6
      have := at_most b.val.swap
      omega
    have z : (right j x b).m=0 := by
      change -moved j x (Dance.theirs (turn b) true)=_
      rw [show moved j x (Dance.theirs (turn b) true)=0 from blocked k _ _,neg_zero]
    exact (exit_positive h.turn (p.turn h) d a).ne' z
  have major := ((exposed h).mp p).2.1
  have both : ¬(25 ∉ b.val.1 ∨ 25 ∉ b.val.2) :=
    fun z => (by linarith [rate (j:=j) x b z])
  push_neg at both
  have prod : 18 ≤ count b.val * count b.val.swap := by
    by_contra! alt
    have m := product (n:=17) (b:=b.val) (by omega)
    change 1 ≤ 4*(weight b.val*weight b.val.swap) at major
    norm_num at m
    linarith
  have cases : ∀ i ∈ List.range 6, ∀ k ∈ List.range 6, 18 ≤ i*k →
      i=5 ∧ (k=4 ∨ k=5) ∨ i=4 ∧ k=5 := by decide +kernel
  exact ⟨both.1,both.2,cases _ (List.mem_range.mpr (by omega)) _
    (List.mem_range.mpr (by omega)) prod⟩

theorem above_unit (fx : F j x=x) (p : Branching (left j x b) (right j x b)) :
    slope (left j x b) (right j x b) = 100/81 ∨
    slope (left j x b) (right j x b) = 625/324 := by
  change 4*(weight b.val*weight b.val.swap) = _ ∨ 4*(weight b.val*weight b.val.swap) = _
  rcases (possible fx p).2.2 with ⟨e,k|k⟩|⟨e,k⟩ <;> norm_num [weight,e,k]

theorem choices_three (fx : F j x=x) {a c : ℝ}
    (r : Pair (left j x b) (right j x b) a c) :
    let s := left j x b
    let t := right j x b
    a=ends s t ∨ a=starts s t ∨ a=bias s t/(1-slope s t) ∨
      a=high s t ∧ ¬Branching s t := by
  have h := ok (j:=j) x b
  by_cases p : Branching (left j x b) (right j x b)
  · have d : 1 < slope (left j x b) (right j x b) := by rcases above_unit fx p with k|k <;> linarith
    rcases at_most_three (ordered h) d ((combined h).mp r).1 with e|e|e
    · exact .inl e
    · exact .inr (.inl e)
    exact .inr (.inr (.inl e))
  exact .inr (.inr (.inr ⟨(one_pair h p r).1,p⟩))

#print axioms possible
#print axioms above_unit
#print axioms choices_three
end
end DoubleSix.PassBlock
