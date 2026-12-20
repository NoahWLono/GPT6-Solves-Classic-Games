import DoubleSix.Capacity
import DoubleSix.Recent

/-! Exact 64-bit coding at all checker turn boundaries reached from
the standard opening. This statement deliberately uses only a necessary
condition, so no enumeration of histories is involved. -/
namespace DoubleSix.Static
open DoubleSix.Rules

abbrev SearchBoard := { b : Board // live 15 b ∧ previous b }

def index64 (b : SearchBoard) : Fin (2^64) :=
  ⟨recentRank 15 table15 b.val,
    Nat.lt_of_lt_of_le (recent_forward table15_ok b.property.1 b.property.2).1 recent_bits.2⟩

theorem index64_equal (a b : SearchBoard) : index64 a = index64 b ↔ Perm a.val b.val := by
  rw [Fin.ext_iff]
  exact recent_injective table15_ok a.property.1 b.property.1 a.property.2 b.property.2

theorem index64_inverse (b : SearchBoard) :
    ∃ c, recentUnrank 15 table15 (index64 b).val = some c ∧
          live 15 c ∧ previous c ∧ Perm c b.val :=
  (recent_forward table15_ok b.property.1 b.property.2).2

theorem turn_fits {b : Board} {r : Result} {d e : ℕ} (liveStart : live 15 b)
    (die : 1 ≤ d ∧ d ≤ 6) (h : r ∈ moves b d e) (continues : ¬finished r.2.swap) :
    ∃ c : SearchBoard, c.val = r.2.swap ∧ (index64 c).val < 18334992034513260059 := by
  have a : live 15 r.2.swap := ⟨valid_swap (turn_valid liveStart.1 h),
    turn_unlocked h liveStart.2.1,continues⟩
  refine ⟨⟨_,a,after_turn die h⟩,rfl,?_⟩
  rw [← recent_total]
  exact (recent_forward table15_ok a (after_turn die h)).1

theorem recent_capacity {d : ℕ} (key : SearchBoard → Fin d)
    (lossless : ∀ a b, key a = key b → Perm a.val b.val) :
    18334992034513260059 ≤ d := by
  rw [← recent_total]
  let R := Fin (total 15 24 (recent 15))
  have every (i : R) : ∃ b : SearchBoard, (index64 b).val = i.val := by
    obtain ⟨b,_,h,t,e⟩ := recent_backward table15_ok i.isLt
    exact ⟨⟨b,h,t⟩,e⟩
  let choice (i : R) := Classical.choose (every i)
  have one : Function.Injective (fun i : R => key (choice i)) := by
    intro i j e
    have eq := (index64_equal _ _).mpr (lossless _ _ e)
    exact Fin.ext ((Classical.choose_spec (every i)).symm.trans
      ((congrArg Fin.val eq).trans (Classical.choose_spec (every j))))
  have le := Fintype.card_le_of_injective _ one
  simpa only [R,Fintype.card_fin] using le

#print axioms index64_equal
#print axioms index64_inverse
#print axioms turn_fits
#print axioms recent_capacity
end DoubleSix.Static
