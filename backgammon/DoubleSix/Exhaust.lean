import DoubleSix.Mandatory

namespace DoubleSix.Rules.Burden
open DoubleSix.Rules.Stride (flag mobile solid prefix_double blocked stack_step)

def lowers (b : Board) (d : Nat) :=
  progressDie d ∧ ∀ r ∈ moves b d d, height r.2.swap + 2 ≤ height b

variable {b z : Board} {p q n : Nat} {tr : Path} {ds : List Nat} {r : Result}

theorem six_turn (m : mobile b) : lowers b 6 := by
  obtain ⟨p,a⟩ := m
  refine ⟨by decide,fun r h => ?_⟩
  have k := sixes (prefix_double h) (by simp)
  have pos := must_play h a
  rw [symmetry]
  omega

theorem paid_entry (a : Allows b 3 25) (m : r ∈ moves b 3 3) :
    base r.2 + 1 ≤ base b := by
  have k := prefix_double m
  have g := must_play m a
  rcases r with ⟨tr,z⟩
  change Prefix b [3,3,3,3] tr z at k
  cases k with
  | nil => simp at g
  | @more _ _ u _ _ _ first tail =>
    have e := first.2.2.2.2.2.1 a.2.2.1
    subst u
    have w := earn first (by simp [costly,risk])
    have q := descend tail (by simp)
    change base z + 1 ≤ _
    omega

theorem short_entry (v : Valid n b) (a : Allows b 3 25)
    (free : 25 ∉ b.2) (no : ¬mobile b.swap) (m : r ∈ moves b 3 3)
    (short : r.1.length < 4) (long : 2 ≤ r.1.length) :
    base r.2 + 2 ≤ base b := by
  have k := prefix_double m
  rcases r with ⟨tr,z⟩
  change Prefix b [3,3,3,3] tr z at k
  change base z + 2 ≤ _
  cases k with
  | nil => simp at long
  | @more _ _ u _ _ _ first rest =>
    have e := first.2.2.2.2.2.1 a.2.2.1
    subst u
    have w := earn first (by simp [costly,risk])
    cases rest with
    | nil => simp at long
    | @more _ _ j _ _ _ second tail =>
      by_cases c : costly (applyStep b 3 25) j
      · have y := after_hit v free no a second c
        have k := must_consume tail (by simp) y (fun ok => closed m short ok)
        have g := weak second
        split at k <;> omega
      · have g := earn second c
        have t := descend tail (by simp)
        omega

theorem entry (v : Valid n b) (no : ¬mobile b.swap) (a : Allows b 3 25)
    (h : 25 ∈ b.2 ∨ b.2.count 3=0) : lowers b 3 := by
  refine ⟨by decide,fun r m => ?_⟩
  rw [symmetry]
  have f : flag b.1=1 := if_pos a.2.2.1
  have o : flag r.2.2 ≤ 1 := by unfold Stride.flag; split <;> decide
  unfold height
  by_cases stays : 25 ∈ r.2.1
  · have k := (bar_debit (prefix_double m) (by simp) stays).2
    have len := (four_entries m a stays).2
    have eq := (entry_run (prefix_double m) (by simp) a stays).2.1
    have g : flag r.2.1=1 := if_pos stays
    omega
  have g : flag r.2.1=0 := if_neg stays
  have e := paid_entry a m
  by_cases other : 25 ∈ b.2
  · have t : flag b.2=1 := if_pos other
    omega
  by_cases short : r.1.length < 4
  · by_cases long : 2 ≤ r.1.length
    · have t := short_entry v a other no m short long
      omega
    rw [Stride.entry_short m a.2.2.1 (h.resolve_left other) (by omega)]
    omega
  have k := budget (prefix_double m) (by simp) (g:=false) (by simp)
  have t := pool_free v no other
  omega

theorem before_bar (no : ¬mobile b) (free : 25 ∉ b.1) (bar : 25 ∈ b.2)
    (hp : 6 ∈ b.1) (low : 3 ∈ b.1) (v : Valid n b) : lowers b 3 := by
  refine ⟨by decide,fun r m => ?_⟩
  rw [symmetry]
  have g := prefix_double m
  have f : flag b.2 = 1 := if_pos bar
  have h : flag r.2.1 = 0 := if_neg (fun z =>
    free ((bar_debit g (by simp) z).1))
  have o : flag r.2.2 ≤ 1 := by unfold Stride.flag; split <;> decide
  unfold height
  by_cases short : r.1.length < 4
  · have k : clear b 6 :=
      ⟨by decide,by decide,hp,free,List.count_eq_zero.mpr
        (v.2.2.2.2 3 low (by decide) (by decide))⟩
    have u := must_consume g (by simp) k (fun ok => closed m short ok)
    rw [if_pos rfl] at u
    omega
  have k := budget g (by simp) (g:=true) (fun _ => gates no free)
  have w := pool_gated b.2
  omega

theorem no_risk (h : solid b.2) (a : Allows b 3 p) :
    ¬costly b p ∧ solid (applyStep b 3 p).2 := by
  constructor
  · intro k
    have s := k.2
    unfold risk at s
    exact h _ (by omega) (by omega) k.1.2
  · intro i lo hi eq
    obtain ⟨le,w⟩ := decrease a (q:=i) (by omega)
    exact h _ lo hi (by omega)

theorem solid_turn (m : Prefix b ds tr z) (all : ∀ i ∈ ds, i=3) (h : solid b.2)
    (own : 25 ∉ b.1) : height z + tr.length ≤ height b := by
  induction m with
  | nil => simp
  | @more w i u _ _ _ a rest ih =>
    have eq := all i List.mem_cons_self
    subst i
    obtain ⟨no,good⟩ := no_risk h a
    have k := ih (fun j hj => all j (List.mem_cons_of_mem _ hj)) good
      (fun hit => own (entry_previous a hit))
    have f := flag_step a
    unfold height at *
    rw [List.length_cons]
    by_cases hit : blot w 3 u
    · have lim : 25-(u-3) ≤ 6 := Nat.le_of_not_lt fun y => h _ y
        (by have := hit.1; omega) hit.2
      have y := (three a).2.2 hit (fun e => own (e ▸ a.2.2.1)) lim
      have t : flag (applyStep w 3 u).2 ≤ 1 := by unfold Stride.flag; split <;> decide
      omega
    have y := earn a no
    rw [show (applyStep w 3 u).2=w.2 by simp [applyStep,hit]] at k
    omega

theorem stack (a : Allows b 3 p) (many : 2 ≤ b.1.count p) (hi : 3 < p)
    (own : 25 ∉ b.1) (h : solid b.2) : lowers b 3 := by
  refine ⟨by decide,fun r hr => ?_⟩
  have ex : candidate b 3 3 ([(3,p),(3,p)],applyStep (applyStep b 3 p) 3 p) :=
    ⟨[3,3,3,3],by simp [orders],.more a (.more (stack_step a many hi) (.nil _ _))⟩
  have steps : 2 ≤ r.1.length := (((moves_iff _ _ _ _).mp hr).2 _ ex).1
  have k := solid_turn (prefix_double hr) (by simp) h own
  rw [symmetry]
  omega

#print axioms entry
#print axioms before_bar
#print axioms stack
end DoubleSix.Rules.Burden
