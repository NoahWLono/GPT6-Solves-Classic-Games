import DoubleSix.Rules

namespace DoubleSix.Rules

def weight (p : Nat) : Nat :=
  if p = 0 then 0 else if p % 3 = 1 then p / 3 + 1
  else if p % 3 = 2 then 9 + p / 3
  else 8 + (p / 3) * (p / 3 + 1) / 2

def cost (s : Side) := (s.map weight).sum
def total (b : Board) := cost b.1 + cost b.2

theorem erase_cost {p : Nat} {s : Side} (h : p ∈ s) :
    cost s = weight p + cost (s.erase p) := by
  induction s with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : a = p
    · subst a; simp [cost]
    · have ne : p ≠ a := Ne.symm e
      have mem : p ∈ l := (List.mem_cons.mp h).resolve_left ne
      have eq := ih mem
      simp [cost, List.erase_cons, e] at *
      omega

theorem cost_bound (s : Side) (h : ∀ p ∈ s, p ≤ 25) : cost s ≤ 44*s.length := by
  have small : ∀ p ∈ List.range 26, weight p ≤ 44 := by decide +kernel
  induction s with
  | nil => decide
  | cons p l ih =>
    have b := small p (List.mem_range.mpr (Nat.lt_succ_of_le (h p List.mem_cons_self)))
    have c := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [cost] at *
    omega

theorem initial_bound {b : Board} (h : Valid 15 b) : total b ≤ 1320 := by
  obtain ⟨l,r,ca,cb,_⟩ := h
  have x := cost_bound _ ca
  have y := cost_bound _ cb
  unfold total
  omega

def progressDie (d : Nat) := d ∈ [3,6]

theorem weights : ∀ p ∈ List.range 26, 0 < p → ∀ d ∈ [3,6],
    weight (p-d) < weight p ∧
    (d < p → weight (p-d) + weight 25 < weight p + weight (25-(p-d))) := by
  decide +kernel

theorem decreases {b : Board} {p d : Nat} (a : Allows b d p) (ev : progressDie d) :
    total (applyStep b d p) < total b := by
  obtain ⟨_,_,hp,pos,bound,_,_⟩ := a
  have f := weights p (List.mem_range.mpr (Nat.lt_succ_of_le bound)) pos d ev
  have source := erase_cost hp
  unfold total applyStep
  simp only [cost, List.map_cons,List.sum_cons]
  unfold cost at source
  split
  · rename_i hit
    have hitmem : 25-(p-d) ∈ b.2 := List.count_pos_iff.mp (by rw [hit.2]; decide)
    have victim := erase_cost hitmem
    have gain := f.2 hit.1
    unfold cost at victim
    simp only [List.map_cons,List.sum_cons]
    omega
  · omega

theorem progress_prefix {b z : Board} {ds : List Nat} {tr : Path}
    (h : Prefix b ds tr z) (ev : ∀ d ∈ ds, progressDie d) :
    total z + tr.length ≤ total b := by
  induction h with
  | nil => simp
  | more a _ ih =>
    have x := decreases a (ev _ List.mem_cons_self)
    have y := ih (fun d hd => ev d (List.mem_cons_of_mem _ hd))
    rw [List.length_cons]
    omega

theorem progress_turn {b : Board} {r : Result} {d e : Nat}
    (h : r ∈ moves b d e) (hd : progressDie d) (he : progressDie e) :
    total r.2.swap + r.1.length ≤ total b := by
  obtain ⟨ds,hm,hp⟩ := ((moves_iff _ _ _ _).mp h).1
  have ev : ∀ i ∈ ds, progressDie i := by
    intro i hi
    unfold orders at hm
    split at hm
    · simp at hm; subst ds
      simp at hi; subst i; exact hd
    · simp at hm
      rcases hm with rfl | rfl <;> simp at hi <;>
        rcases hi with rfl|rfl <;> assumption
  have z := progress_prefix hp ev
  unfold total at *
  simp only [Prod.fst_swap,Prod.snd_swap]
  omega

#print axioms progress_turn
end DoubleSix.Rules
