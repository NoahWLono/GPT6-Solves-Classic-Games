import DoubleSix.Rules

/-! One-step hit images. This concerns all static sides and individual
steps before the whole-roll maximization of dice usage. -/
namespace DoubleSix.Rules

def hitTarget (x : Side) :=
  ∃ q : Nat, 1 ≤ q ∧ q < 25 ∧ x.count q = 1 ∧ (25 ∈ x → 19 ≤ q)

theorem hit_necessary {b : Board} {n d p : Nat} (v : Valid n b)
    (a : Allows b d p) (h : blot b d p) :
    hitTarget (applyStep b d p).1 := by
  obtain ⟨dp,d6,_,_,bound,bar,_⟩ := a
  obtain ⟨strict,one⟩ := h
  have pos : 1 ≤ p-d := by omega
  have top : p-d < 25 := by omega
  have empty : p-d ∉ b.1.erase p := by
    intro m
    exact v.2.2.2.2 _ (List.mem_of_mem_erase m) pos top
      (List.count_pos_iff.mp (by rw [one]; decide))
  refine ⟨p-d,pos,top,?_,?_⟩
  · simp [applyStep,List.count_cons,List.count_eq_zero_of_not_mem empty]
  intro hb
  rcases List.mem_cons.mp hb with e|m
  · omega
  have := bar (List.mem_of_mem_erase m)
  omega

theorem hit_sufficient {x : Side} (range : ∀ q ∈ x, q ≤ 25) (h : hitTarget x) :
    ∃ (b : Board) (d p : Nat), Valid x.length b ∧ Allows b d p ∧
        blot b d p ∧ (applyStep b d p).1.Perm x := by
  obtain ⟨q,lo,hi,one,entry⟩ := h
  have mem : q ∈ x := List.count_pos_iff.mp (by rw [one];decide)
  let tail := x.erase q
  have absent : q ∉ tail := by
    intro z
    have pos := List.count_pos_iff.mpr z
    unfold tail at pos
    rw [List.count_erase_self,one] at pos
    omega
  have perm : (q::tail).Perm x := (List.perm_cons_erase mem).symm
  have len : tail.length+1 = x.length := perm.length_eq
  let p := if 19 ≤ q then 25 else q+1
  let d := p-q
  have short : q < p ∧ p ≤ 25 ∧ p ≤ q+6 := by unfold p;split <;> omega
  have step : p-d=q := by unfold d;omega
  let y := List.replicate tail.length 0
  let b : Board := (p::tail, (25-q)::y)
  have clear : 25-q ∉ y := by
    intro z
    have r := (List.mem_replicate.mp z).2
    omega
  have target : b.2.count (25-(p-d)) = 1 := by
    simp [b,step,List.count_cons,List.count_eq_zero_of_not_mem clear]
  have v : Valid x.length b := by
    refine ⟨len,by simp [b,y,len],?_,?_,?_⟩
    · intro r mr
      rcases List.mem_cons.mp mr with rfl|z
      · omega
      exact range _ (List.mem_of_mem_erase z)
    · intro r mr
      rcases List.mem_cons.mp mr with rfl|z
      · omega
      have := (List.mem_replicate.mp z).2
      omega
    intro r mr low high conflict
    rcases List.mem_cons.mp conflict with e|z
    · have eq : r=q := by omega
      rcases List.mem_cons.mp mr with first|later
      · omega
      exact absent (eq ▸ later)
    have := (List.mem_replicate.mp z).2
    omega
  have a : Allows b d p := by
    refine ⟨by unfold d;omega,by unfold d;omega,List.mem_cons_self,by omega,by omega,?_,?_⟩
    · intro z
      rcases List.mem_cons.mp z with first|later
      · exact first.symm
      exact if_pos (entry (List.mem_of_mem_erase later))
    rw [if_pos (show d<p by omega)]
    rw [target];exact Nat.le_refl _
  refine ⟨b,d,p,v,a,⟨by omega,target⟩,?_⟩
  simpa [applyStep,b,step] using perm

theorem hit_characterization {x : Side} (range : ∀ q ∈ x, q ≤ 25) :
    hitTarget x ↔ ∃ (b : Board) (d p : Nat), Valid x.length b ∧
      Allows b d p ∧ blot b d p ∧ (applyStep b d p).1.Perm x := by
  refine ⟨hit_sufficient range,?_⟩
  rintro ⟨b,d,p,v,a,h,e⟩
  obtain ⟨q,l,u,c,w⟩ := hit_necessary v a h
  exact ⟨q,l,u,(e.count_eq q).symm.trans c,fun m => w (e.mem_iff.mpr m)⟩

#print axioms hit_necessary
#print axioms hit_sufficient
#print axioms hit_characterization
end DoubleSix.Rules
