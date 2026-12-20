import DoubleSix.Fits
import DoubleSix.Progress
import Mathlib.Data.List.Count

/-! Convert the 25 recorded counts to a full side including off.
All equivalences are up to permutation of unlabelled men. -/
namespace DoubleSix.Static
open DoubleSix.Rules

structure Coordinate where
  label : ℕ → ℕ
  bounds : ∀ i, i ≤ 24 → 0 < label i ∧ label i ≤ 25
  once : ∀ i j, i ≤ 24 → j ≤ 24 → label i = label j → i=j
  full : ∀ j, 0 < j → j ≤ 25 → ∃ i ≤ 24, label i = j

def front : Coordinate where
  label i := if i=0 then 25 else i
  bounds := by intro i h; split <;> omega
  once := by intro i j a b h; split at h <;> split at h <;> omega
  full := by
    intro j u h
    by_cases e : j = 25
    · exact ⟨0,by decide,e.symm⟩
    · exact ⟨j,by omega,if_neg (by omega)⟩

def back : Coordinate where
  label i := 25-i
  bounds := by intro i h; omega
  once := by intro i j a b h; omega
  full := by intro j u h; exact ⟨25-j,by omega,by omega⟩

variable (c : Coordinate) (f : ℕ → ℕ)

def bag : ℕ → Side
| 0 => List.replicate (f 0) (c.label 0)
| p+1 => List.replicate (f (p+1)) (c.label (p+1)) ++ bag p

theorem bag_length (p : ℕ) : (bag c f p).length = mass f p := by
  induction p with
  | zero => simp [bag,mass]
  | succ p ih => simp [bag,mass,ih]

theorem bag_mem {p a : ℕ} (h : a ∈ bag c f p) : ∃ i ≤ p, a = c.label i := by
  induction p with
  | zero =>
    rw [bag,List.mem_replicate] at h
    exact ⟨0,le_rfl,h.2⟩
  | succ p ih =>
    rw [bag,List.mem_append,List.mem_replicate] at h
    rcases h with m|m
    · exact ⟨_,le_rfl,m.2⟩
    · obtain ⟨i,l,e⟩ := ih m
      exact ⟨i,by omega,e⟩

theorem bag_count {p i : ℕ} (a : p ≤ 24) (b : i ≤ p) :
    (bag c f p).count (c.label i) = f i := by
  induction p with
  | zero =>
    obtain rfl : i=0 := by omega
    rw [bag,List.count_replicate_self]
  | succ p ih =>
    rw [bag,List.count_append]
    by_cases e : i=p+1
    · subst i
      have miss : c.label (p+1) ∉ bag c f p := by
        intro h
        obtain ⟨j,l,u⟩ := bag_mem _ _ h
        have := c.once _ _ a (by omega) u
        omega
      rw [List.count_replicate_self,List.count_eq_zero_of_not_mem miss,Nat.add_zero]
    · have ne : c.label (p+1) ≠ c.label i := by
        intro eq
        exact e (c.once _ _ a (by omega) eq).symm
      rw [ih (by omega) (by omega),List.count_replicate,if_neg (by simpa using ne),Nat.zero_add]

def side (k : ℕ) := List.replicate k 0 ++ bag c f 24

theorem side_length (k : ℕ) : (side c f k).length = k + mass f 24 := by
  simp [side,bag_length]

theorem side_zero (k : ℕ) : (side c f k).count 0 = k := by
  have miss : 0 ∉ bag c f 24 := by
    intro h
    obtain ⟨i,l,t⟩ := bag_mem _ _ h
    have := (c.bounds i l).1
    omega
  rw [side,List.count_append,List.count_replicate_self,List.count_eq_zero_of_not_mem miss,Nat.add_zero]

theorem side_count (k i : ℕ) (h : i ≤ 24) : (side c f k).count (c.label i) = f i := by
  have ne := (c.bounds i h).1
  rw [side,List.count_append,bag_count _ _ le_rfl h,List.count_replicate,
    if_neg (by simp only [beq_iff_eq]; omega),Nat.zero_add]

def onBoard (l : Side) := ∀ i ∈ l, i ≤ 25

theorem side_bounds (k : ℕ) : onBoard (side c f k) := by
  intro i h
  rw [side,List.mem_append,List.mem_replicate] at h
  rcases h with ⟨_,rfl⟩|h
  · decide
  obtain ⟨j,t,rfl⟩ := bag_mem _ _ h
  exact (c.bounds j t).2

def histogram (l : Side) (i : ℕ) := l.count (c.label i)

theorem reconstruct {l : Side} (u : onBoard l) :
    (side c (histogram c l) (l.count 0)).Perm l := by
  apply List.perm_iff_count.mpr
  intro a
  by_cases z : a=0
  · subst a; exact side_zero _ _ _
  by_cases b : a ≤ 25
  · obtain ⟨i,h,rfl⟩ := c.full _ (by omega) b
    exact side_count _ _ _ _ h
  · exact (List.count_eq_zero_of_not_mem (fun h => b (side_bounds _ _ _ a h))).trans
      (List.count_eq_zero_of_not_mem (fun h => b (u a h))).symm

theorem accounting {l : Side} (u : onBoard l) :
    l.count 0 + mass (histogram c l) 24 = l.length := by
  rw [← side_length]
  exact (reconstruct _ u).length_eq

theorem positive_iff {l : Side} (u : onBoard l) :
    0 < mass (histogram c l) 24 ↔ active l := by
  have h := accounting c u
  rw [show 0 < mass (histogram c l) 24 ↔ l.count 0 < l.length by omega,List.count_lt_length_iff]
  simp only [active,Nat.pos_iff_ne_zero]

#print axioms reconstruct
end DoubleSix.Static
