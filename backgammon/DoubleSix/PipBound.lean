import DoubleSix.Padded

namespace DoubleSix.Rules.Race
def chip (p : Nat) := if p=0 then 0 else 2*p+1
def high (s : Side) := if ∃ p ∈ s, 1<p then 1 else 0
def clock (s : Side) := (s.map chip).sum + high s
def turns (s : Side) := (clock s+5)/6
def horizon (b : Board) := min (2*turns b.1-1) (2*turns b.2)

theorem high_max (s : Side) : high s ≤ 1 := by unfold high; split <;> decide

variable {a c : Side} {b z : Board} {d p e n : Nat} {ds : List Nat} {tr : Path}

theorem small (h : high a=0) (m : p ∈ a) : p ≤ 1 := by
  apply Nat.le_of_not_gt; intro gt
  have q : high a=1 := if_pos ⟨p,m,gt⟩
  omega

theorem measure (m : permitted a d p) (hd : die d) :
    high (advance a d p) ≤ high a ∧
    clock (advance a d p)+2 ≤ clock a ∧
    (high (advance a d p)=0 → clock (advance a d p)+3 ≤ clock a) ∧
    (1<d → high a=1 → clock (advance a d p)+4 ≤ clock a) := by
  have h := erase_sum chip m.1
  have pos := m.2.1
  have diepos := hd.1
  have upper := high_max a
  have decrease : high (advance a d p) ≤ high a := by
    by_cases old : high a=0
    · have lim := small old m.1
      have no : ¬ ∃ q ∈ advance a d p, 1<q := by
        rintro ⟨q,hq,gt⟩
        rcases List.mem_cons.mp hq with rfl|rest
        · omega
        · have t := small old (List.mem_of_mem_erase rest)
          omega
      rw [old,show high (advance a d p)=0 from if_neg no]
      omega
    · have := high_max (advance a d p)
      omega
  have exact : clock a=chip p+((a.erase p).map chip).sum+high a := by rw [clock,h]
  have after : clock (advance a d p)=chip (p-d)+((a.erase p).map chip).sum+
      high (advance a d p) := rfl
  have bounds : chip (p-d)+2 ≤ chip p ∧ (p=1 → chip (p-d)+3 ≤ chip p) ∧
      (1<p → 1<d → chip (p-d)+4 ≤ chip p) := by
    unfold chip; split <;> split <;> omega
  refine ⟨decrease,by omega,?_,?_⟩
  · intro nh
    by_cases old : high a=0
    · have := small old m.1; omega
    · omega
  · intro gt big
    have far : ∃ q ∈ a, 1<q := by
      unfold high at big; split at big
      · assumption
      · contradiction
    obtain ⟨q,mem,first⟩ := far
    have hi : 1<p := by
      rcases m.2.2 with bigger|⟨_,eq|overshoot⟩
      · omega
      · omega
      · have := overshoot q mem; omega
    omega

theorem at_least (v : Valid n b) (sep : apart b) (o : active b.2)
    (pr : Prefix b ds tr z) : clock z.1+2*tr.length ≤ clock b.1 := by
  induction pr with
  | nil => simp
  | more allow _ ih =>
    have hd : die _ := ⟨allow.1,allow.2.1⟩
    have m := (measure ((independence v sep o hd).mp allow) hd).2.1
    have h := ih (preserve v allow) (stays sep allow) (by rw [no_hit sep allow]; exact o)
    rw [no_hit sep allow] at h
    simp only [List.length_cons,Prod.fst] at *
    omega

theorem two (v : Valid n b) (sep : apart b) (o : active b.2)
    (ne : d ≠ e) (pr : Prefix b [d,e] tr z) (len : tr.length=2) :
    clock z.1+6 ≤ clock b.1 := by
  cases pr with
  | nil => contradiction
  | @more _ _ p _ _ _ one rest =>
    cases rest with
    | nil => simp at len
    | @more _ _ q _ _ _ second done =>
      cases done with
      | nil =>
        have hd : die d := ⟨one.1,one.2.1⟩
        have he : die e := ⟨second.1,second.2.1⟩
        have m := measure ((independence v sep o hd).mp one) hd
        have n := measure ((independence (preserve v one) (stays sep one)
          (by rw [no_hit sep one]; exact o) he).mp second) he
        have mid := high_max (applyStep b d p).1
        have src := high_max b.1
        rw [no_hit (stays sep one) second,no_hit sep one]
        rw [no_hit sep one] at n mid
        simp only [Prod.fst] at n mid ⊢
        unfold die at hd he
        omega

theorem clock_limit (home : ∀ p ∈ a, p ≤ 6) : clock a ≤ 13*a.length+1 := by
  have h : (a.map chip).sum ≤ 13*a.length := by
    induction a with
    | nil => simp
    | cons p s ih =>
      have l := home p List.mem_cons_self
      have m := ih (fun q hq => home q (List.mem_cons_of_mem _ hq))
      have b : chip p ≤ 13 := by unfold chip; split <;> omega
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      omega
  unfold clock; have := high_max a; omega

theorem turns_home (home : ∀ p ∈ a, p ≤ 6) (len : a.length ≤ 15) : turns a ≤ 33 := by
  have := clock_limit home
  unfold turns; omega

theorem live_turns (l : active a) : 1 ≤ turns a := by
  obtain ⟨p,h,gt⟩ := l
  have eq := erase_sum chip h
  have pos : 0 < chip p := by unfold chip; split <;> omega
  unfold turns clock; omega

theorem zero_turns (h : ¬active a) : turns a=0 := by
  have s : (a.map chip).sum=0 := by
    induction a with
    | nil => rfl
    | cons p l ih =>
      have e : p=0 := Nat.eq_zero_of_not_pos fun y => h ⟨_,List.mem_cons_self,y⟩
      have t := ih (fun ⟨i,m,y⟩ => h ⟨i,List.mem_cons_of_mem _ m,y⟩)
      simp [t,e,chip]
  have no : ¬∃ q ∈ a, 1<q := by rintro ⟨q,m,gt⟩; exact h ⟨q,m,by omega⟩
  simp [turns,clock,s,high,no]

theorem drop {r : Result} (v : Valid n b) (sep : apart b) (l : active b.1)
    (o : active b.2) (hd : die d) (he : die e) (m : r ∈ moves b d e) :
    turns r.2.1 < turns b.1 := by
  obtain ⟨ds,h,pr,fin⟩ := uses v sep o hd he m
  rcases fin with len|off
  · have paid : clock r.2.1+6 ≤ clock b.1 := by
      unfold orders at h
      split at h
      · simp at h; subst ds
        have t := at_least v sep o pr
        simp at len; omega
      · rename_i ne
        simp at h
        rcases h with rfl|rfl
        · exact two v sep o ne pr len
        · exact two v sep o (Ne.symm ne) pr len
    unfold turns; omega
  · rw [zero_turns off]; exact live_turns l

theorem decreases {r : Result} (v : Valid n b) (sep : apart b) (l : active b.1)
    (o : active b.2) (hd : die d) (he : die e) (m : r ∈ moves b d e) :
    horizon r.2.swap < horizon b ∧ apart r.2.swap := by
  obtain ⟨ds,_,pr⟩ := ((moves_iff _ _ _ _).mp m).1
  obtain ⟨next,eq⟩ := continuation pr sep
  have smaller := drop v sep l o hd he m
  have pos := live_turns o
  refine ⟨?_,exchange next⟩
  simp only [horizon,Prod.fst_swap,Prod.snd_swap,eq]; omega

#print axioms decreases
#print axioms turns_home
end DoubleSix.Rules.Race
