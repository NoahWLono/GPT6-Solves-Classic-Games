import DoubleSix.HomeSteps

/-! Certify coverage of all shapes by induction, with a witness index
for inserting any one of the six possible home distances. -/
namespace DoubleSix.Endgame.Steps
open DoubleSix.Rules DoubleSix.Rules.Race
open DoubleSix.Bear (dice)

variable (w : Steps)

def growth (n i : Nat) := (w.side i).length < n →
  ∀ d ∈ dice, let j := w.insert i d
              j < w.n+1 ∧ 0 < j ∧ Same (d :: w.side i) (w.side j) ∧
                (w.side j).length = (w.side i).length+1

instance (n i : Nat) : Decidable (w.growth n i) := by unfold growth; dsimp; infer_instance

def Reach (n : Nat) := w.side 0 = [] ∧ ∀ i < w.n+1, w.growth n i
instance (n : Nat) : Decidable (w.Reach n) := by unfold Reach; infer_instance

variable {w} {n l : Nat} {a : Side}

theorem extend (h : w.Reach n) (cnt : l ≤ n) (e : a ∈ pool l) :
    ∃ i, i < w.n+1 ∧ (a ≠ [] → 0 < i) ∧ Same a (w.side i) ∧ (w.side i).length ≤ l := by
  induction l generalizing a with
  | zero =>
    simp only [pool,List.mem_singleton] at e
    exact ⟨0,by omega,by simp [e],by simp [Same,e,h.1],by simp [h.1]⟩
  | succ l ih =>
    rcases List.mem_cons.mp e with nil|cons
    · exact ⟨0,by omega,by simp [nil],by simp [Same,nil,h.1],by simp [h.1]⟩
    obtain ⟨d,hd,t⟩ := List.mem_flatMap.mp cons
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp t
    obtain ⟨i,hi,_,same,len⟩ := ih (by omega) hs
    obtain ⟨j,p,b,z⟩ := h.2 i hi (by omega) d hd
    refine ⟨w.insert i d,j,fun _ => p,Same.trans ?_ b,by omega⟩
    unfold Same thin at *
    simp only [List.filter_cons]
    split
    · exact same.cons _
    exact same

def sheet (w : Steps) (b q : Nat) (col : Nat → Nat) : Sheet where
  toChart := w.chart
  n := w.n
  b := b
  q := q
  col := col

theorem spans (h : w.Reach n) (b q : Nat) (col : Nat → Nat) :
    (w.sheet b q col).book.spans n := by
  intro s hs nz
  obtain ⟨i,hi,p,r,_⟩ := extend h le_rfl hs
  exact ⟨i,List.mem_range.mpr hi,p nz,r⟩

#print axioms spans
end DoubleSix.Endgame.Steps
