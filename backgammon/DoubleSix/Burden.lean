import DoubleSix.Rapid

/-! A cheaper height. Four hits by threes may now have zero base cost.
They have to be charged collectively over a maximal turn. -/
namespace DoubleSix.Rules.Burden

open DoubleSix.Rules.Stride (mobile solid flag)

def price (p : Nat) := Stride.price p -
  if p%3=0 then min 4 (p/3-2) else 0
def sideCost (s : Side) := (s.map price).sum
def base (b : Board) := sideCost b.1 + sideCost b.2
def height (b : Board) := base b + flag b.1 + flag b.2

def risk (q : Nat) : Prop := q=10 ∨ q=13 ∨ q=16 ∨ q=19
instance (q : Nat) : Decidable (risk q) := by unfold risk; infer_instance

theorem table : ∀ p ∈ List.range 26, 0 < p →
    price (p-6) + 2 ≤ price p ∧
    (6 < p → price (p-6)+price 25+3 ≤ price p+price (25-(p-6))) ∧
    price (p-3) + (if p=6 then 2 else 1) ≤ price p ∧
    (3 < p → price (p-3)+price 25+
       (if risk (25-(p-3)) then 0 else (if p≠25 ∧ 25-(p-3)≤6 then 2 else 1))
       ≤ price p+price (25-(p-3))) := by decide +kernel

theorem cut {p : Nat} {s : Side} (h : p ∈ s) :
    sideCost s = price p + sideCost (s.erase p) := by
  induction s with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : a=p
    · subst a; simp [sideCost]
    · have ne := Ne.symm e
      have eq := ih ((List.mem_cons.mp h).resolve_left ne)
      simp [sideCost,List.erase_cons,e,ne] at *
      omega

theorem bound (s : Side) (h : ∀ p ∈ s, p ≤ 25) :
    sideCost s + flag s ≤ 42*s.length := by
  have small : ∀ p ∈ List.range 26, price p + (if p=25 then 1 else 0) ≤ 42 := by
    decide +kernel
  induction s with
  | nil => simp [sideCost,Stride.flag]
  | cons p l ih =>
    have b := small p (List.mem_range.mpr (Nat.lt_succ_of_le (h p List.mem_cons_self)))
    have c := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [sideCost,List.map_cons,List.sum_cons,Stride.flag,List.mem_cons,List.length_cons] at *
    by_cases l1 : 25 ∈ l <;> by_cases p1 : p=25 <;> simp [l1,p1,eq_comm] at * <;> omega

theorem height_bound {n : Nat} {b : Board} (v : Valid n b) : height b ≤ 84*n := by
  have x := bound _ v.2.2.1
  have y := bound _ v.2.2.2.1
  rw [v.1] at x
  rw [v.2.1] at y
  unfold height base; omega

theorem symmetry (b : Board) : height b.swap = height b := by
  simp only [height,base,Prod.fst_swap,Prod.snd_swap]; omega

variable {b z : Board} {d p : Nat} {tr : Path} {ds : List Nat}

theorem material (a : Allows b d p) :
    (¬blot b d p → base (applyStep b d p) + price p = base b + price (p-d)) ∧
    (blot b d p → base (applyStep b d p) + price p + price (25-(p-d)) =
        base b + price (p-d) + price 25) := by
  have source := cut a.2.2.1
  constructor
  · intro no
    simp only [base,applyStep,if_neg no,sideCost,List.map_cons,List.sum_cons] at *
    omega
  · intro hit
    have victim := cut (List.count_pos_iff.mp (by rw [hit.2]; decide) :
        25-(p-d) ∈ b.2)
    simp only [base,applyStep,if_pos hit,sideCost,List.map_cons,List.sum_cons] at *
    omega

theorem flag_step (a : Allows b d p) : flag (applyStep b d p).1 ≤ flag b.1 := by
  unfold Stride.flag
  by_cases h : 25 ∈ (applyStep b d p).1
  · rw [if_pos h,if_pos (entry_previous a h)]; decide
  · rw [if_neg h]; omega

theorem six (a : Allows b 6 p) : height (applyStep b 6 p) + 2 ≤ height b := by
  have hp := a.2.2.2.2.1
  have t := table p (List.mem_range.mpr (by omega)) a.2.2.2.1
  have f := flag_step a
  unfold height
  by_cases h : blot b 6 p
  · have m := (material a).2 h
    have k := t.2.1 h.1
    have w : flag (applyStep b 6 p).2 ≤ 1 := by unfold Stride.flag; split <;> decide
    omega
  · have m := (material a).1 h
    rw [show (applyStep b 6 p).2=b.2 by simp [applyStep,h]]
    omega

def costly (b : Board) (p : Nat) : Prop := blot b 3 p ∧ risk (25-(p-3))
instance (b : Board) (p : Nat) : Decidable (costly b p) := by unfold costly; infer_instance

theorem three (a : Allows b 3 p) :
    base (applyStep b 3 p) + (if costly b p then 0 else 1) ≤ base b ∧
    (¬blot b 3 p → base (applyStep b 3 p) + (if p=6 then 2 else 1) ≤ base b) ∧
    (blot b 3 p → p≠25 → 25-(p-3)≤6 → base (applyStep b 3 p) + 2 ≤ base b) := by
  have hp := a.2.2.2.2.1
  have t := table p (List.mem_range.mpr (by omega)) a.2.2.2.1
  by_cases h : blot b 3 p
  · have m := (material a).2 h
    have k := t.2.2.2 h.1
    refine ⟨?_,fun no => (no h).elim,?_⟩
    · simp only [costly,h,true_and]
      split
      · rename_i y; rw [if_pos y] at k; omega
      · rename_i y; rw [if_neg y] at k; split at k <;> omega
    intro _ ne low
    have g : ¬risk (25-(p-3)) := by unfold risk; omega
    rw [if_neg g,if_pos ⟨ne,low⟩] at k
    omega
  · have m := (material a).1 h
    simp only [costly,h,false_and,if_false]
    refine ⟨?_,fun _ => ?_,fun hit => hit.elim⟩ <;> have z := t.2.2.1 <;> split at z <;> omega

theorem weak (a : Allows b 3 p) : base (applyStep b 3 p) ≤ base b :=
  Nat.le_trans (Nat.le_add_right _ _) (three a).1

theorem earn (a : Allows b 3 p) (no : ¬costly b p) :
    base (applyStep b 3 p)+1 ≤ base b := by
  simpa only [if_neg no] using (three a).1

theorem descend (m : Prefix b ds tr z) (h : ∀ i ∈ ds, i=3) : base z ≤ base b := by
  induction m with
  | nil => exact Nat.le_refl _
  | @more _ i _ _ _ _ a _ ih =>
    have eq := h i List.mem_cons_self
    subst i
    exact Nat.le_trans (ih (fun j hj => h j (List.mem_cons_of_mem _ hj))) (weak a)

theorem sixes (m : Prefix b ds tr z) (h : ∀ i ∈ ds, i=6) :
    height z + 2*tr.length ≤ height b := by
  induction m with
  | nil => simp
  | @more _ i _ _ _ _ a _ ih =>
    have eq := h i List.mem_cons_self
    subst i
    have g := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    have q := six a
    rw [List.length_cons]
    omega

#print axioms three
end DoubleSix.Rules.Burden
