import DoubleSix.ParallelSum

/-! A bridge to the scalar endgame verifier. -/
namespace DoubleSix.Endgame.Sheet
open DoubleSix.Rules DoubleSix.Lanes
open DoubleSix.Bear (rolls)
variable {w : Sheet} {i j k : Nat} {l : List Nat}

theorem known (a : i < w.n+1) (d : j < w.n+1) (x : 0 < i) (y : 0 < j) :
    w.book.known i j := by
  refine ⟨a,d,?_⟩
  change (if i=0 ∨ j=0 then _ else 36*w.single i j) ≤ 2*(36*w.q)
  rw [if_neg (by omega),single]
  omega

theorem numbered (a : w.book.known i j) : 0 < i ∧ 0 < j := by
  have m := a.2.2
  simp only [book] at m
  split at m <;> omega

theorem price (c : w.Columns) (p : 0 < j) (d : j < w.n+1) (a : k < w.n+1) :
    w.book.price j k = 36 * w.val k (j-1) := by
  have tj : j-1 < w.n := by omega
  by_cases h : k=0
  · subst k
    rw [c.unit tj,Book.price,if_pos rfl]
    change 2*(36*w.q) = _
    ring
  have hq := (c.ok a).2 _ tj
  simp only [Book.price,book,if_neg h,if_neg (show ¬(j=0 ∨ k=0) by omega),single]
  omega

theorem rollmax (c : w.Columns) (p : 0 < j) (d : j < w.n+1) (clip : Bool)
    (e : ∀ k ∈ l, k < w.n+1) :
    ((l.map (w.book.amount clip j)).foldr max 0) = 36*w.cell clip l (j-1) := by
  induction l with
  | nil => simp [cell]
  | cons k l ih =>
    have e₀ : w.book.amount clip j k = 36*w.figure clip (j-1) k := by
      rw [Book.amount,price c p d (e _ List.mem_cons_self),figure]
      cases clip
      · rfl
      change max (36*w.q) (36*w.val k (j-1)) = 36*max w.q (w.val k (j-1))
      omega
    rw [List.map_cons,List.foldr_cons,e₀,ih (fun t ht => e t (List.mem_cons_of_mem _ ht))]
    simp only [cell,List.map_cons,List.foldr_cons]
    omega

theorem total (h : w.Columns) (p : 0 < j) (d : j < w.n+1) (clip : Bool) (e : w.Legal i) :
    w.book.total clip i j = 36*w.field clip i (j-1) := by
  unfold Book.total field
  rw [← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro r hr
  exact rollmax h p d clip (e r hr).2

theorem row (c : w.Columns) (e : w.Legal i) (a : i < w.n+1) (x : 0 < i → w.Flat i) :
    w.book.row i := by
  refine ⟨fun r hr => (e r hr).1,?_⟩
  intro j d
  change j < w.n+1 at d
  refine ⟨known a d,?_⟩
  intro v
  obtain ⟨p,t⟩ := numbered v
  refine ⟨?_,?_,total c t d true e⟩
  · intro r hr k hk
    exact or_iff_not_imp_left.mpr fun z => known d ((e r hr).2 k hk) t (Nat.pos_of_ne_zero z)
  rw [total c t d false e,decisive c e (x p) (by omega : j-1 < w.n),Nat.sub_add_cancel t]
  simp [book,show i ≠ 0 from p.ne',show j ≠ 0 from t.ne']

#print axioms row
end DoubleSix.Endgame.Sheet
