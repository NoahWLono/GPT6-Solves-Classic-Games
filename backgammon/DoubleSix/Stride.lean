import DoubleSix.Escape

/-! Faster forced completion using double six when feasible, otherwise
a two-checker stack or a clearing entry. The additional bar term pays
for clearing the bar with just one move. -/
namespace DoubleSix.Rules.Stride

def price (p : Nat) := if p=0 then 0 else weight p + if p=24 then 2 else 1
def sidePrice (s : Side) := (s.map price).sum
def base (b : Board) := sidePrice b.1 + sidePrice b.2
def flag (s : Side) : Nat := if 25 ∈ s then 1 else 0
def height (b : Board) := base b + flag b.1 + flag b.2
def step (d : Nat) := if d=6 then 2 else 1
def solid (s : Side) := ∀ q, 6 < q → q ≤ 24 → s.count q ≠ 1
def guarded (b : Board) (d : Nat) :=
  d=6 ∨ 25 ∈ b.2 ∨ (25 ∉ b.1 ∧ solid b.2)

theorem tests : ∀ p ∈ List.range 26, 0 < p → ∀ d ∈ [3,6],
    price (p-d) + step d ≤ price p ∧
    (d < p → price (p-d) + price 25 + step d +
       (if d=6 ∨ (p≠25 ∧ 25-(p-d) ≤ 6) then 1 else 0) ≤
       price p + price (25-(p-d))) := by decide +kernel

theorem cut {p : Nat} {s : Side} (h : p ∈ s) :
    sidePrice s = price p + sidePrice (s.erase p) := by
  induction s with
  | nil => contradiction
  | cons a l ih =>
    by_cases e : a=p
    · subst a; simp [sidePrice]
    · have ne := Ne.symm e
      have eq := ih ((List.mem_cons.mp h).resolve_left ne)
      simp [sidePrice,List.erase_cons,e,ne] at *
      omega

theorem bound (s : Side) (h : ∀ p ∈ s, p ≤ 25) :
    sidePrice s + flag s ≤ 46*s.length := by
  have small : ∀ p ∈ List.range 26, price p + (if p=25 then 1 else 0) ≤ 46 := by
    decide +kernel
  induction s with
  | nil => simp [sidePrice,flag]
  | cons p l ih =>
    have b := small p (List.mem_range.mpr (Nat.lt_succ_of_le (h p List.mem_cons_self)))
    have c := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    simp only [sidePrice,List.map_cons,List.sum_cons,flag,List.mem_cons,List.length_cons] at *
    by_cases l1 : 25 ∈ l <;> by_cases p1 : p=25 <;> simp [l1,p1,eq_comm] at * <;> omega

theorem height_bound {n : Nat} {b : Board} (v : Valid n b) : height b ≤ 92*n := by
  have x := bound _ v.2.2.1
  have y := bound _ v.2.2.2.1
  rw [v.1] at x
  rw [v.2.1] at y
  unfold height base; omega

theorem symmetry (b : Board) : height b.swap = height b := by
  simp only [height,base,Prod.fst_swap,Prod.snd_swap]; omega

variable {b z : Board} {p d : Nat} {tr : Path}

theorem one (a : Allows b d p) (ev : progressDie d) :
    base (applyStep b d p) + step d ≤ base b ∧
    (guarded b d → height (applyStep b d p) + step d ≤ height b ∧
      guarded (applyStep b d p) d) := by
  have hp := a.2.2.1
  have high := a.2.2.2.2.1
  have test := tests p (List.mem_range.mpr (by omega)) a.2.2.2.1 d ev
  have source := cut hp
  have old := entry_previous a
  have le : flag (applyStep b d p).1 ≤ flag b.1 := by
    unfold flag
    by_cases h : 25 ∈ (applyStep b d p).1
    · rw [if_pos h,if_pos (old h)]; omega
    · rw [if_neg h]; omega
  by_cases hit : blot b d p
  · have victim := cut (List.count_pos_iff.mp (by rw [hit.2]; decide) :
        25-(p-d) ∈ b.2)
    have gain := test.2 hit.1
    have delta : base (applyStep b d p) + step d +
        (if d=6 ∨ (p≠25 ∧ 25-(p-d) ≤ 6) then 1 else 0) ≤ base b := by
      simp only [base,applyStep,if_pos hit,sidePrice,List.map_cons,List.sum_cons] at *
      omega
    have bar : 25 ∈ (applyStep b d p).2 := by simp [applyStep,hit]
    refine ⟨by omega, fun guard => ⟨?_,.inr (.inl bar)⟩⟩
    have new : flag (applyStep b d p).2=1 := if_pos bar
    by_cases prior : 25 ∈ b.2
    · have oldFlag : flag b.2=1 := if_pos prior
      unfold height; omega
    · have gain' : d=6 ∨ (p≠25 ∧ 25-(p-d) ≤ 6) := by
        rcases guard with e|h|⟨free,g⟩
        · exact .inl e
        · contradiction
        · right
          exact ⟨fun e => free (e ▸ hp),Nat.le_of_not_gt fun h =>
            g _ h (by have := hit.1; omega) hit.2⟩
      rw [if_pos gain'] at delta
      unfold height; omega
  · have same : (applyStep b d p).2 = b.2 := by simp [applyStep,hit]
    have delta : base (applyStep b d p) + step d ≤ base b := by
      simp only [base,applyStep,if_neg hit,sidePrice,List.map_cons,List.sum_cons] at *
      omega
    refine ⟨delta, fun g => ⟨?_,?_⟩⟩
    · unfold height; rw [same]; omega
    · unfold guarded; rw [same]
      rcases g with e|h|⟨f,t⟩
      · exact .inl e
      · exact .inr (.inl h)
      · exact .inr (.inr ⟨fun h => f (old h),t⟩)

theorem along {ds : List Nat} (pr : Prefix b ds tr z) (ev : progressDie d)
    (rep : ∀ u ∈ ds, u=d) :
    base z + tr.length * step d ≤ base b ∧
      (guarded b d → height z + tr.length * step d ≤ height b) := by
  induction pr with
  | nil => simp
  | @more b u p ds tr z a _ ih =>
    have eq := rep _ List.mem_cons_self
    subst u
    have drop := one a ev
    have after := ih fun x hx => rep x (List.mem_cons_of_mem _ hx)
    rw [List.length_cons, Nat.succ_mul]
    refine ⟨by omega,fun g => ?_⟩
    obtain ⟨q,r⟩ := drop.2 g
    have k := after.2 r
    omega

theorem prefix_double {r : Result} (m : r ∈ moves b d d) :
    Prefix b [d,d,d,d] r.1 r.2 := by
  obtain ⟨ds,hd,h⟩ := ((moves_iff _ _ _ _).mp m).1
  simp [orders] at hd
  exact hd ▸ h

theorem full {r : Result} (ev : progressDie d) (g : guarded b d)
    (m : r ∈ moves b d d) :
    height r.2.swap + r.1.length * step d ≤ height b := by
  rw [symmetry]
  exact (along (prefix_double m) ev (by simp)).2 g

#print axioms full
end DoubleSix.Rules.Stride
