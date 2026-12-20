import Std

/-! Relative checker coordinates. List order is immaterial to membership. -/
namespace DoubleSix.Rules

abbrev Side := List Nat
abbrev Board := Side × Side
abbrev Action := Nat × Nat -- die, source
abbrev Path := List Action
abbrev Result := Path × Board

def Perm (b c : Board) : Prop := b.1.Perm c.1 ∧ b.2.Perm c.2

def Valid (n : Nat) (b : Board) : Prop :=
  b.1.length = n ∧ b.2.length = n ∧
  (∀ p ∈ b.1, p ≤ 25) ∧ (∀ p ∈ b.2, p ≤ 25) ∧
  ∀ p ∈ b.1, 0 < p → p < 25 → 25-p ∉ b.2

def Allows (b : Board) (d p : Nat) : Prop :=
  1 ≤ d ∧ d ≤ 6 ∧ p ∈ b.1 ∧ 1 ≤ p ∧ p ≤ 25 ∧
  (25 ∈ b.1 → p = 25) ∧
  (if d < p then b.2.count (25-(p-d)) ≤ 1
   else (∀ r ∈ b.1, r ≤ 6) ∧ (p = d ∨ ∀ r ∈ b.1, r ≤ p))

instance (b : Board) (d p : Nat) : Decidable (Allows b d p) := by
  unfold Allows
  infer_instance

def blot (b : Board) (d p : Nat) : Prop :=
  d < p ∧ b.2.count (25-(p-d)) = 1

instance (b : Board) (d p : Nat) : Decidable (blot b d p) := by unfold blot; infer_instance

def applyStep (b : Board) (d p : Nat) : Board :=
  ((p-d) :: b.1.erase p,
   if blot b d p then 25 :: b.2.erase (25-(p-d)) else b.2)

theorem reentry {b : Board} {d p : Nat} (a : Allows b d p) (h : 25 ∈ b.1) :
    p = 25 ∧ (applyStep b d p).1 = (25-d)::b.1.erase 25 := by
  obtain ⟨_,_,_,_,_,bar,_⟩ := a
  rw [bar h]
  exact ⟨rfl,rfl⟩

theorem bearing {b : Board} {d p : Nat} (a : Allows b d p) (h : p ≤ d) :
    (∀ r ∈ b.1, r ≤ 6) ∧ (p = d ∨ ∀ r ∈ b.1, r ≤ p) ∧
    applyStep b d p = (0::b.1.erase p, b.2) := by
  obtain ⟨_,_,_,_,_,_,rule⟩ := a
  rw [if_neg (Nat.not_lt.mpr h)] at rule
  exact ⟨rule.1,rule.2,by simp [applyStep,blot,Nat.not_lt.mpr h,Nat.sub_eq_zero_of_le h]⟩

theorem hitting {b : Board} {d p : Nat} (a : Allows b d p) (h : blot b d p) :
    (applyStep b d p).2.count 25 = b.2.count 25 + 1 ∧
    (applyStep b d p).2.count (25-(p-d)) = 0 := by
  have pos := a.2.2.2.2.1
  have dh := h.1
  have ne : 25 ≠ 25-(p-d) := by omega
  simp [applyStep,h,List.count_cons,List.count_erase_of_ne ne,
    ne,Ne.symm ne,List.count_erase_self,h.2]

theorem preserve {n : Nat} {b : Board} {d p : Nat} (v : Valid n b)
    (h : Allows b d p) : Valid n (applyStep b d p) := by
  obtain ⟨la,lb,ca,cb,disj⟩ := v
  obtain ⟨hd,_,hp,_,bound,_,rule⟩ := h
  have len := (List.perm_cons_erase hp).length_eq
  simp only [List.length_cons] at len
  have rem : ∀ r ∈ b.1.erase p, r ≤ 25 :=
    fun r hr => ca r (List.mem_of_mem_erase hr)
  unfold Valid applyStep
  simp only [List.length_cons,← len,la,true_and,List.mem_cons]
  split
  · rename_i hit
    have hmem : 25-(p-d) ∈ b.2 := List.count_pos_iff.mp (by rw [hit.2]; decide)
    have len' := (List.perm_cons_erase hmem).length_eq
    refine ⟨len'.symm.trans lb, ?_, ?_, ?_⟩
    · rintro r (rfl|hr)
      · omega
      · exact rem r hr
    · intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · decide
      · exact cb r (List.mem_of_mem_erase hr)
    · intro r hr pos lt m
      rcases List.mem_cons.mp m with hm|hm
      · omega
      rcases hr with rfl|hr
      · have z := List.count_pos_iff.mpr hm
        rw [List.count_erase_self,hit.2] at z
        omega
      · exact disj r (List.mem_of_mem_erase hr) pos lt (List.mem_of_mem_erase hm)
  · rename_i nh
    refine ⟨lb, ?_, cb, ?_⟩
    · rintro r (rfl|hr)
      · omega
      · exact rem r hr
    · intro r hr pos lt m
      rcases hr with rfl|hr
      · have pd : d < p := by omega
        rw [if_pos pd] at rule
        exact nh ⟨pd, Nat.le_antisymm rule (List.count_pos_iff.mpr m)⟩
      · exact disj r (List.mem_of_mem_erase hr) pos lt m

theorem allows_perm {b c : Board} (h : Perm b c) (d p : Nat) :
    Allows b d p ↔ Allows c d p := by
  simp only [Allows, h.1.mem_iff, h.2.count_eq]

theorem step_perm {b c : Board} (h : Perm b c) (d p : Nat) :
    Perm (applyStep b d p) (applyStep c d p) := by
  simp only [applyStep,Perm,blot,h.2.count_eq]
  exact ⟨(h.1.erase p).cons _, by split; exact (h.2.erase _).cons _; exact h.2⟩

/-- Legal prefixes for a fixed order. Stopping is allowed here, before the
global maximum-use filter. -/
inductive Prefix : Board → List Nat → Path → Board → Prop
| nil (b ds) : Prefix b ds [] b
| more {b d p ds tr z} : Allows b d p → Prefix (applyStep b d p) ds tr z →
    Prefix b (d::ds) ((d,p)::tr) z

def paths (b : Board) : List Nat → List Result
| [] => [([],b)]
| d::ds => ([],b) :: ((List.range 26).filter fun p => decide (Allows b d p)).flatMap fun p =>
    (paths (applyStep b d p) ds).map fun r => ((d,p)::r.1,r.2)

theorem paths_iff (b : Board) (ds : List Nat) (tr : Path) (z : Board) :
    (tr,z) ∈ paths b ds ↔ Prefix b ds tr z := by
  induction ds generalizing b tr z with
  | nil =>
    constructor
    · simp only [paths,List.mem_singleton,Prod.mk.injEq]
      rintro ⟨rfl,rfl⟩
      exact .nil _ _
    · intro h; cases h; exact List.mem_cons_self
  | cons d ds ih =>
    simp only [paths,List.mem_cons,Prod.mk.injEq,List.mem_flatMap,List.mem_filter,
      List.mem_range,decide_eq_true_eq,List.mem_map]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨p,⟨_,a⟩,⟨x,y⟩,hx,h1,h2⟩)
      · exact .nil _ _
      · subst tr z
        exact .more a ((ih _ _ _).mp hx)
    · intro h
      cases h with
      | nil => exact .inl ⟨rfl,rfl⟩
      | @more _ _ p _ tail _ a rest =>
        exact .inr ⟨p,⟨Nat.lt_succ_of_le a.2.2.2.2.1,a⟩,(tail,z),(ih _ _ _).mpr rest,rfl,rfl⟩

def orders (d e : Nat) := if d=e then [[d,d,d,d]] else [[d,e],[e,d]]
def candidate (b : Board) (d e : Nat) (r : Result) : Prop :=
  ∃ ds ∈ orders d e, Prefix b ds r.1 r.2

def noWorse (a b : Path) : Prop :=
  b.length ≤ a.length ∧
  (a.length = 1 → b.length = 1 → (b.headD (0,0)).1 ≤ (a.headD (0,0)).1)

instance (a b : Path) : Decidable (noWorse a b) := by unfold noWorse; infer_instance

def Turn (b : Board) (d e : Nat) (r : Result) : Prop :=
  candidate b d e r ∧ ∀ t, candidate b d e t → noWorse r.1 t.1

def moves (b : Board) (d e : Nat) :=
  let all := (orders d e).flatMap (paths b)
  all.filter fun r => all.all fun t => decide (noWorse r.1 t.1)

theorem moves_iff (b : Board) (d e : Nat) (r : Result) :
    r ∈ moves b d e ↔ Turn b d e r := by
  have mem (t : Result) : t ∈ (orders d e).flatMap (paths b) ↔ candidate b d e t := by
    cases t
    simp [List.mem_flatMap, candidate, paths_iff]
  simp only [moves,List.mem_filter,mem,List.all_eq_true,decide_eq_true_eq,Turn]

theorem swap_roll (b : Board) (d e : Nat) (r : Result) :
    r ∈ moves b d e ↔ r ∈ moves b e d := by
  have h (t : Result) : candidate b d e t ↔ candidate b e d t := by
    by_cases eq : d=e
    · subst e; rfl
    simp [candidate,orders,eq,Ne.symm eq,or_comm]
  simp only [moves_iff,Turn,h]

theorem prefix_valid {b z : Board} {ds : List Nat} {tr : Path} {n : Nat}
    (h : Prefix b ds tr z) (v : Valid n b) : Valid n z := by
  induction h with
  | nil => exact v
  | more a _ ih => exact ih (preserve v a)

theorem turn_valid {b : Board} {d e n : Nat} {r : Result} (v : Valid n b)
    (h : r ∈ moves b d e) : Valid n r.2 := by
  obtain ⟨_,_,p⟩ := ((moves_iff _ _ _ _).mp h).1
  exact prefix_valid p v

#print axioms moves_iff
#print axioms turn_valid
end DoubleSix.Rules
