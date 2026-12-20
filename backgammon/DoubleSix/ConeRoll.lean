import DoubleSix.StaticBoard
import DoubleSix.Premium

/-! On nonempty rolls of any real normalized solution the checker value
is higher for the player holding the cube. -/
namespace DoubleSix.PassBlock
open Full Unlimited Rules Arena
open Dance (ours theirs eval)
open Bear (rolls sum_mono)
open Executable (terms)
noncomputable section
variable {j : Bool} {x : Node → ℝ} {b : Position}

theorem blocked (k : count b.val = 6) (p : Bool) (c : Rights) :
    moved j x (b,p,c) = 0 := by
  have same : faces b.val = diceSet :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (show diceSet.card ≤ count b.val by rw [k];decide +kernel)
  have off (r : Roll) (a : r ∈ rolls) : idle b.val r = true := by
    obtain ⟨i,hi,w⟩ := List.mem_flatMap.mp a
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp w
    refine decide_eq_true ⟨(mem.mp ?_).2,(mem.mp ?_).2⟩
    · rw [same]; exact List.mem_toFinset.mpr hi
    rw [same]; exact List.mem_toFinset.mpr hk
  have zero (l : List Roll) (hl : ∀ r ∈ l, r ∈ rolls) :
      (l.map fun r => if idle b.val r then (0:ℝ) else eval j x (b,p,c) r).sum=0 := by
    induction l with
    | nil => rfl
    | cons r l ih =>
      rw [List.map_cons,List.sum_cons,off r (hl r List.mem_cons_self),
        ih (fun d hd => hl d (List.mem_cons_of_mem _ hd))]
      simp
  exact div_eq_zero_iff.mpr (.inl (zero rolls (fun _ h => h)))

variable (fx : F j x=x)
include fx
theorem roll_order (b : Position) (p : Bool) (r : Roll) :
    eval j x (b,p,some true) r ≤ eval j x (b,p,some false) r := by
  let t := (b,p,some true)
  let s := (b,p,some false)
  let g := terms (unitRoll j)
  have leaf (m : Plays t r) :
      pay _ x (next g t t.2.2 r m) ≤ pay _ x (next g s s.2.2 r m) := by
    by_cases h : finished m.val.2.swap
    · simp [next,h,pay,t,s,g,terms,unitRoll,Cube.factor]
    let w : Position := ⟨m.val.2.swap,valid_swap (turn_valid b.property.1 m.property),
      turn_unlocked m.property b.property.2.1,h⟩
    simp only [next,dif_neg h,pay,Sum.elim_inr]
    exact (Premium.hull j fx (w,!p,none)).1
  obtain ⟨⟨m,e⟩,l⟩ := all_actions g t t.2.2 r (pay _ x)
  obtain ⟨⟨n,f⟩,u⟩ := all_actions g s s.2.2 r (pay _ x)
  by_cases q : p=true
  · have a := l n
    rw [if_pos (show t.2.1=true from q)] at a
    exact a.trans ((leaf n).trans_eq f.symm)
  have a := u m
  rw [if_neg (show ¬ s.2.1=true from q)] at a
  exact e.le.trans ((leaf m).trans a)

theorem moved_order (b : Position) (p : Bool) :
    moved j x (b,p,some true) ≤ moved j x (b,p,some false) := by
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_mono
  intro r _
  simp only
  split
  · exact le_rfl
  exact roll_order fx b p r

theorem advantages (b : Position) :
    (left j x b).m ≤ (left j x b).n ∧ (right j x b).m ≤ (right j x b).n :=
  ⟨moved_order fx b false,neg_le_neg (moved_order fx (turn b) true)⟩

#print axioms blocked
#print axioms advantages
end
end DoubleSix.PassBlock
