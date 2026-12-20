import DoubleSix.Factor

/-! A packed integer for a fixed-order suffix. The first term is the
number of checker steps. The low part is an arbitrary bounded price. -/
namespace DoubleSix.Factor
open DoubleSix.Rules

def pack (v : Price) (q : Nat) (a : Result) := a.1.length*q + v a.2

def peak (z : Nat) : List Nat → Nat
  | [] => z
  | t::l => max t (peak z l)

theorem peak_le (z w : Nat) (l : List Nat) :
    peak z l ≤ w ↔ z ≤ w ∧ ∀ t ∈ l, t ≤ w := by
  induction l with
  | nil => simp [peak]
  | cons t l ih => simp [peak,Nat.max_le,ih,and_assoc,and_left_comm,and_comm]

theorem shift (a : Result) (v : Price) (q d p : Nat) :
    pack v q (push d p a) = q + pack v q a := by
  simp only [pack,push,List.length_cons,Nat.add_mul,Nat.one_mul]
  omega

def raw (v : Price) (q : Nat) (b : Board) : List Nat → Nat
  | [] => v b
  | d::l => peak (v b) (((List.range 26).filter (fun p => decide (Allows b d p))).map fun p =>
      q + raw v q (applyStep b d p) l)

theorem raw_upper (v : Price) (q : Nat) (b : Board) (l : List Nat) (w : Nat) :
    raw v q b l ≤ w ↔ ∀ r, Has b l r → pack v q r ≤ w := by
  induction l generalizing b w with
  | nil =>
    constructor
    · rintro u ⟨t,c⟩ h
      change Prefix b [] t c at h
      cases h
      simpa [pack] using (show v b ≤ w from u)
    · intro f
      simpa [pack,raw] using f ([],b) (.nil _ _)
  | cons d l ih =>
    rw [raw,peak_le]
    constructor
    · rintro ⟨base,next⟩ ⟨t,z⟩ h
      change Prefix b (d::l) t z at h
      cases h with
      | nil => simpa [pack] using base
      | @more _ _ p _ s _ a path =>
        have mem : p ∈ (List.range 26).filter (fun t => decide (Allows b d t)) :=
          List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le a.2.2.2.2.1),decide_eq_true a⟩
        have high := next _ (List.mem_map.mpr ⟨p,mem,rfl⟩)
        have bound := (ih (applyStep b d p) (raw v q (applyStep b d p) l)).mp
          (Nat.le_refl _) (s,z) path
        change pack v q (push d p (s,z)) ≤ w
        rw [shift]
        exact Nat.le_trans (Nat.add_le_add_left bound q) high
    · intro f
      refine ⟨?_,?_⟩
      · simpa [pack] using f ([],b) (.nil _ _)
      intro _ hu
      obtain ⟨p,mem,rfl⟩ := List.mem_map.mp hu
      have a := of_decide_eq_true (List.mem_filter.mp mem).2
      have each (r : Result) (h : Has (applyStep b d p) l r) :
          q + pack v q r ≤ w := by
        rw [← shift r _ _ d p]
        exact f _ (.more a h)
      have pos : q ≤ w := Nat.le_trans (Nat.le_add_right _ _) (each ([],_) (.nil _ _))
      have low : raw v q (applyStep b d p) l ≤ w-q := by
        apply (ih _ _).mpr
        intro t ht
        have u := each t ht
        omega
      omega

theorem agrees {v : Price} {q : Nat} (bound : ∀ b, v b < q) (b : Board) (l : List Nat) :
    raw v q b l = pack v q (fixed v b l) := by
  obtain ⟨a,t⟩ := optimize v b l
  apply Nat.le_antisymm
  · apply (raw_upper _ _ _ _ _).mpr
    intro r h
    have x := (t _ h).1.1
    by_cases eq : (fixed v b l).1.length = r.1.length
    · have y := (t _ h).2 (sameFirst a h eq)
      unfold pack
      rw [eq]
      exact Nat.add_le_add_left y _
    · have gap : r.1.length+1 ≤ (fixed v b l).1.length := by omega
      have u := Nat.mul_le_mul_right q gap
      rw [Nat.add_mul,Nat.one_mul] at u
      have j := bound r.2
      unfold pack
      omega
  · exact (raw_upper _ _ _ _ _).mp (Nat.le_refl _) _ a

theorem sum_same {a b : Side} (h : List.Perm a b) : a.sum = b.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ x y => exact x.trans y

theorem cache_step {b : Board} {p d : Nat} (h : Allows b d p) :
    (applyStep b d p).1.sum < b.1.sum ∧ ((applyStep b d p).2 = b.2 ∨
      (applyStep b d p).2.count 25 = b.2.count 25 + 1) := by
  constructor
  · have m := sum_same (List.perm_cons_erase h.2.2.1)
    have a := h.1
    have u := h.2.2.2.1
    simp only [applyStep,List.sum_cons] at m ⊢
    omega
  · by_cases u : blot b d p
    · exact .inr (hitting h u).1
    · exact .inl (by simp [applyStep,u])

#print axioms agrees
#print axioms cache_step
end DoubleSix.Factor
