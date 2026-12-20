import DoubleSix.Symmetry
import DoubleSix.Exact
import Mathlib.Data.List.Sort

/-! Sorted coordinates. Generate only the allowed weakly increasing lists.
For the second player exclude points occupied by the first. -/
namespace DoubleSix.Canonical
open DoubleSix.Rules DoubleSix.Full DoubleSix.Symmetry
open DoubleSix.Enumerate (select Fifteen contexts contexts_all)

def sort (x : Side) : Side := x.mergeSort (fun a b => decide (a ≤ b))

theorem sorted (x : Side) : (sort x).Sorted (· ≤ ·) := List.sorted_mergeSort' _ _
theorem rearrange (x : Side) : (sort x).Perm x := List.mergeSort_perm _ _

theorem sort_unique {x y : Side} : sort x = sort y ↔ x.Perm y := by
  constructor
  · intro e
    exact (rearrange x).symm.trans (e.symm ▸ rearrange y : (sort x).Perm y)
  · intro h
    exact List.eq_of_perm_of_sorted ((rearrange x).trans (h.trans (rearrange y).symm))
      (sorted x) (sorted y)

def board (b : Board) : Board := (sort b.1,sort b.2)

theorem perm (b : Board) : Perm (board b) b := ⟨rearrange _,rearrange _⟩

def position (b : Position) : Position :=
  ⟨board b.val,(perm b.val).valid.mpr b.property.1,
    (perm b.val).unlock.mpr b.property.2.1,mt (perm b.val).live.mp b.property.2.2⟩

theorem key {a b : Position} : position a = position b ↔ Perm a.val b.val := by
  simp only [position,Subtype.mk.injEq,board,Prod.mk.injEq,sort_unique,Perm]

theorem idem (a : Position) : position (position a) = position a := key.mpr (perm a.val)

def sides (ban : Side) : ℕ → ℕ → List Side
| 0, _ => [[]]
| n+1, i => ((List.range 26).filter (fun p => decide (i ≤ p ∧
    (0 < p → p < 25 → 25-p ∉ ban)))).flatMap fun p =>
    (sides ban n p).map (p :: ·)

theorem sides_iff {ban x : Side} {n i : ℕ} :
    x ∈ sides ban n i ↔ x.length = n ∧ x.Sorted (· ≤ ·) ∧
      ∀ p ∈ x, i ≤ p ∧ p ≤ 25 ∧ (0 < p → p < 25 → 25-p ∉ ban) := by
  induction n generalizing x i with
  | zero =>
    cases x <;> simp [sides]
  | succ n ih =>
    cases x with
    | nil => simp [sides]
    | cons p x =>
      simp only [sides,List.mem_flatMap,List.mem_filter,List.mem_range,decide_eq_true_eq,
        List.mem_map,List.cons.injEq,List.length_cons,Nat.succ.injEq,List.Sorted,
        List.pairwise_cons]
      constructor
      · rintro ⟨q,⟨h,l,a⟩,y,e,rfl,rfl⟩
        obtain ⟨len,ord,g⟩ := ih.mp e
        refine ⟨len,⟨fun j m => (g j m).1,ord⟩,?_⟩
        intro j m
        rcases List.mem_cons.mp m with rfl|m
        · exact ⟨l,by omega,a⟩
        · exact ⟨l.trans (g j m).1,(g j m).2⟩
      · rintro ⟨len,⟨u,ord⟩,g⟩
        obtain ⟨l,h,a⟩ := g p List.mem_cons_self
        refine ⟨p,⟨by omega,l,a⟩,x,ih.mpr ⟨len,ord,?_⟩,rfl,rfl⟩
        intro j m
        exact ⟨u j m,(g j (List.mem_cons_of_mem _ m)).2⟩

theorem no_duplicates (ban : Side) (n i : ℕ) : (sides ban n i).Nodup := by
  induction n generalizing i with
  | zero => simp [sides]
  | succ n ih =>
    rw [sides,List.nodup_flatMap]
    constructor
    · intro p _
      exact (ih p).map (fun _ _ h => (List.cons.inj h).2)
    · apply (List.nodup_range.filter _).imp
      intro p q ne a ha hb
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨y,_,e⟩ := List.mem_map.mp hb
      exact ne (List.cons.inj e).1.symm

def positions (size : Fifteen) : List Position :=
  (sides [] size.val 0).flatMap fun a => (sides a size.val 0).flatMap fun b => select (a,b)

theorem covers (size : Fifteen) (b : Position) : position b ∈ positions size := by
  have v := (position b).property.1
  have w := valid_swap v
  have h := size.property
  refine List.mem_flatMap.mpr ⟨(position b).val.1,
    sides_iff.mpr ⟨v.1.trans h.symm,sorted b.val.1,?_⟩,?_⟩
  · exact fun p m => ⟨Nat.zero_le _,v.2.2.1 _ m,by simp⟩
  refine List.mem_flatMap.mpr ⟨(position b).val.2,
    sides_iff.mpr ⟨v.2.1.trans h.symm,sorted b.val.2,?_⟩,?_⟩
  · exact fun p m => ⟨Nat.zero_le _,v.2.2.2.1 _ m,w.2.2.2.2 _ m⟩
  · change position b ∈ select (position b).val
    rw [select,dif_pos (position b).property]
    exact List.mem_cons_self

def state {C : Type} (s : State C) : State C := (position s.1,s.2)

theorem apply_key {C X : Type} {f : State C → X} (inv : Invariant f) (s : State C) :
    f (state s) = f s := inv _ _ (perm s.1.val) _ _

def domain (size : Fifteen) (k : ℕ) : List (State (Capped k)) :=
  (positions size).flatMap fun b => (contexts k).flatMap fun c =>
    [(b,false,c),(b,true,c)]

theorem contains (size : Fifteen) (k : ℕ) (s : State (Capped k)) :
    state s ∈ domain size k := by
  refine List.mem_flatMap.mpr ⟨_,covers size s.1,
    List.mem_flatMap.mpr ⟨s.2.2,contexts_all _ _,?_⟩⟩
  rcases s with ⟨b,t,c⟩
  cases t <;> simp [state]

#print axioms key
#print axioms no_duplicates
#print axioms contains
end DoubleSix.Canonical
