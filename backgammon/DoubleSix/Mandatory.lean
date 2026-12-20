import DoubleSix.Reserve

/-! A short double-three turn must consume every step that stays legal.
In particular an unblocked step with an empty destination must eventually
be played if no new men can be sent to the mover's own bar. -/
namespace DoubleSix.Rules.Burden
open DoubleSix.Rules.Stride (mobile flag blocked prefix_double)

variable {b z : Board} {p q n : Nat} {tr : Path} {ds : List Nat} {r : Result}

theorem longer (m : Prefix b ds tr z) (all : ∀ i ∈ ds, i=3)
    (short : tr.length < ds.length) (a : Allows z 3 p) :
    Prefix b ds (tr ++ [(3,p)]) (applyStep z 3 p) := by
  induction m with
  | nil =>
    rename_i s dice
    cases dice with
    | nil => simp at short
    | cons i is =>
      have eq := all i List.mem_cons_self
      subst i
      exact .more a (.nil _ _)
  | more x _ ih =>
    apply Prefix.more x
    apply ih (fun i hi => all i (List.mem_cons_of_mem _ hi))
    simpa using short
    exact a

theorem closed (m : r ∈ moves b 3 3) (short : r.1.length < 4) (a : Allows r.2 3 p) :
    False := by
  have k := longer (prefix_double m) (by simp) short a
  have ex : candidate b 3 3 (r.1 ++ [(3,p)],applyStep r.2 3 p) :=
    ⟨_,by simp [orders],k⟩
  have h := (((moves_iff _ _ _ _).mp m).2 _ ex).1
  simp at h
  omega

def clear (b : Board) (p : Nat) := 3 < p ∧ p ≤ 25 ∧ p ∈ b.1 ∧ 25 ∉ b.1 ∧
  b.2.count (25-(p-3)) = 0

theorem available (h : clear b p) : Allows b 3 p := by
  refine ⟨by decide,by decide,h.2.2.1,by have := h.1; omega,h.2.1,fun x => (h.2.2.2.1 x).elim,?_⟩
  rw [if_pos h.1,h.2.2.2.2]
  decide

theorem remains (h : clear b p) (a : Allows b 3 q) (ne : p ≠ q) :
    clear (applyStep b 3 q) p := by
  obtain ⟨lo,up,hp,no,empty⟩ := h
  have f := (decrease a (q:=25-(p-3)) (by omega)).1
  exact ⟨lo,up,List.mem_cons_of_mem _ ((List.mem_erase_of_ne ne).mpr hp),
    fun w => no (entry_previous a w),by omega⟩

theorem must_consume (m : Prefix b ds tr z) (all : ∀ i ∈ ds, i=3) (h : clear b p)
    (stop : Allows z 3 p → False) :
    base z + (if p=6 then 2 else 1) ≤ base b := by
  induction m with
  | nil => exact (stop (available h)).elim
  | @more b i u _ _ _ a rest ih =>
    have eq := all i List.mem_cons_self
    subst i
    have th := fun j hj => all j (List.mem_cons_of_mem 3 hj)
    by_cases ne : p=u
    · subst u
      have notHit : ¬blot b 3 p := fun k => by have := k.2; have := h.2.2.2.2; omega
      have first := (three a).2.1 notHit
      have left := descend rest th
      omega
    have down := ih th (remains h a ne) stop
    exact Nat.le_trans down (weak a)

theorem bar_debit (m : Prefix b ds tr z) (all : ∀ i ∈ ds, i=3) (stays : 25 ∈ z.1) :
    25 ∈ b.1 ∧ base z + tr.length ≤ base b := by
  induction m with
  | nil => exact ⟨stays,by simp⟩
  | @more w i u _ _ _ a rest ih =>
    have eq := all i List.mem_cons_self
    subst i
    obtain ⟨bar,bound⟩ := ih (fun j hj => all j (List.mem_cons_of_mem _ hj)) stays
    have prev := entry_previous a bar
    have get := a.2.2.2.2.2.1 prev
    subst u
    have down := earn a (by simp [costly,risk])
    rw [List.length_cons]
    exact ⟨prev,by omega⟩

theorem after_hit (v : Valid n b) (free : 25 ∉ b.2) (no : ¬mobile b.swap)
    (a : Allows b 3 25) (x : Allows (applyStep b 3 25) 3 p)
    (h : costly (applyStep b 3 25) p) :
    clear (applyStep (applyStep b 3 25) 3 p) (p+3) := by
  have s := h.2
  unfold risk at s
  have hi := x.2.2.2.2.1
  have y : p ∈ b.1 := by
    rcases List.mem_cons.mp x.2.2.1 with e|w
    · omega
    · exact List.mem_of_mem_erase w
  let q := 25-(p-3)
  have ql : 6 < q := by unfold q; omega
  have qu : q < 25 := by unfold q; omega
  have m : q ∈ b.2 := by
    have g := (decrease a qu).1
    have r : (applyStep b 3 25).2.count q = 1 := h.1.2
    exact List.count_pos_iff.mp (by omega)
  have stack : 2 ≤ b.1.count (p+3) := by
    have w := blocked no m ql (by omega) (fun k => (free k).elim)
    rwa [show 31-q=p+3 by unfold q; omega] at w
  have mem : p+3 ∈ (applyStep (applyStep b 3 25) 3 p).1 := by
    apply List.mem_cons_of_mem
    apply (List.mem_erase_of_ne (by omega : p+3 ≠ p)).mpr
    apply List.mem_cons_of_mem
    apply (List.mem_erase_of_ne (by omega : p+3 ≠ 25)).mpr
    exact List.count_pos_iff.mp (by omega)
  have nb : 25 ∉ (applyStep b 3 25).1 := fun g => by
    have := x.2.2.2.2.2.1 g; omega
  have t := v.2.2.2.2 p y (by omega) (by omega)
  have u := (decrease a (q:=25-p) (by omega)).1
  have w := (decrease x (q:=25-p) (by omega)).1
  have ee := List.count_eq_zero.mpr t
  refine ⟨by omega,by omega,mem,fun g => nb (entry_previous x g),?_⟩
  rw [Nat.add_sub_cancel]
  omega

#print axioms after_hit
end DoubleSix.Rules.Burden
