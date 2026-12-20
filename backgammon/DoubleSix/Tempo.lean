import DoubleSix.Stride

namespace DoubleSix.Rules.Stride
def mobile (b : Board) := ∃ p, Allows b 6 p
def lowers (b : Board) (d : Nat) :=
  progressDie d ∧ ∀ r ∈ moves b d d, height r.2.swap + 2 ≤ height b

variable {b : Board} {p d : Nat} {r : Result} {n : Nat}

theorem six (m : mobile b) : lowers b 6 := by
  obtain ⟨p,a⟩ := m
  refine ⟨by decide,fun r h => ?_⟩
  have k := full (by decide : progressDie 6) (.inl rfl) h
  have pos := must_play h a
  simp only [step, if_true] at k
  omega

theorem blocked (m : ¬ mobile b) (hp : p ∈ b.1) (l : 6 < p) (u : p ≤ 25)
    (bar : 25 ∈ b.1 → p=25) : 2 ≤ b.2.count (31-p) := by
  apply Nat.le_of_not_lt
  intro h
  apply m
  refine ⟨p,by decide,by decide,hp,by omega,u,bar,?_⟩
  rw [if_pos l, show 25-(p-6)=31-p by omega]
  omega

theorem stack_step (a : Allows b 3 p) (many : 2 ≤ b.1.count p) (hi : 3 < p) :
    Allows (applyStep b 3 p) 3 p := by
  have mem : p ∈ b.1.erase p := List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
  have up := a.2.2.2.2.1
  have legal := a.2.2.2.2.2.2
  rw [if_pos hi] at legal
  refine ⟨by decide,by decide,List.mem_cons_of_mem _ mem,by omega,up,
    fun h => a.2.2.2.2.2.1 (entry_previous a h),?_⟩
  rw [if_pos hi]
  by_cases hit : blot b 3 p
  · have ne : 25 ≠ 25-(p-3) := by omega
    simp [applyStep,hit,List.count_cons,ne,Ne.symm ne,List.count_erase_self]
    omega
  · simpa [applyStep,hit] using legal

theorem stack (a : Allows b 3 p) (many : 2 ≤ b.1.count p) (hi : 3 < p)
    (g : guarded b 3) : lowers b 3 := by
  refine ⟨by decide,fun r hr => ?_⟩
  have ex : candidate b 3 3 ([(3,p),(3,p)],applyStep (applyStep b 3 p) 3 p) :=
    ⟨[3,3,3,3],by simp [orders],.more a (.more (stack_step a many hi) (.nil _ _))⟩
  have steps : 2 ≤ r.1.length := (((moves_iff _ _ _ _).mp hr).2 _ ex).1
  have k := full (by decide) g hr
  simp [step] at k
  omega

theorem entry_short (m : r ∈ moves b 3 3) (bar : 25 ∈ b.1)
    (open3 : b.2.count 3=0) (short : r.1.length < 2) :
    r.2.2=b.2 := by
  have h := prefix_double m
  rcases r with ⟨tr,z⟩
  change Prefix b [3,3,3,3] tr z at h
  change tr.length < 2 at short
  cases h with
  | nil => rfl
  | @more _ _ p _ tr _ a rest =>
    have e := a.2.2.2.2.2.1 bar
    subst p
    cases rest with
    | nil =>
      have nope : ¬blot b 3 25 := by simp [blot,open3]
      simp [applyStep,nope]
    | more => simp at short; omega

theorem entering (a : Allows b 3 25) (h : 25 ∈ b.2 ∨ b.2.count 3=0) :
    lowers b 3 := by
  refine ⟨by decide,fun r m => ?_⟩
  rw [symmetry]
  have bar := a.2.2.1
  have initial : flag b.1=1 := if_pos bar
  have drop := (along (prefix_double m) (by decide : progressDie 3) (by simp)).1
  simp [step] at drop
  have o : flag r.2.2 ≤ 1 := by unfold flag; split <;> decide
  unfold height
  by_cases stays : 25 ∈ r.2.1
  · have eq := (entry_run (prefix_double m) (by simp) a stays).2.1
    have down := (four_entries m a stays).2
    have next : flag r.2.1=1 := if_pos stays
    omega
  · have next : flag r.2.1=0 := if_neg stays
    have k := must_play m a
    by_cases short : r.1.length < 2
    · rcases h with prior|empty
      · have opp : flag b.2=1 := if_pos prior
        omega
      · rw [entry_short m bar empty short]; omega
    · omega

theorem move3 (hp : p ∈ b.1) (lo : 3 < p) (hi : p ≤ 25)
    (bar : 25 ∈ b.1 → p=25) (open3 : 25-(p-3) ∉ b.2) : Allows b 3 p := by
  refine ⟨by decide,by decide,hp,by omega,hi,bar,?_⟩
  rw [if_pos lo,List.count_eq_zero.mpr open3]; decide

theorem one_bar (v : Valid n b) (m : ¬mobile b)
    (own : 25 ∈ b.1) (free : 25 ∉ b.2) : lowers b 3 ∨ lowers b.swap 3 := by
  by_cases other : 3 ∈ b.2
  · have cnt : 2 ≤ b.2.count 6 := blocked m own (by decide) (by decide) (fun _ => rfl)
    have sixes : 6 ∈ b.2 := List.count_pos_iff.mp (by omega)
    have open3 : 22 ∉ b.1 := (valid_swap v).2.2.2.2 3 other (by decide) (by decide)
    exact .inr (stack (b:=b.swap)
      (move3 sixes (by decide) (by decide) (fun h => (free h).elim) open3)
        cnt (by decide) (.inr (.inl own)))
  · exact .inl (entering (move3 own (by decide) (by decide) (fun _ => rfl) other)
      (.inr (List.count_eq_zero.mpr other)))

theorem paired (a : ¬mobile b) (o : ¬mobile b.swap)
    (free : 25 ∉ b.1) (clear : 25 ∉ b.2) (hp : p ∈ b.1) (u : 6 < p) (l : p ≤ 24) :
    2 ≤ b.1.count p ∧ 2 ≤ b.2.count (31-p) := by
  have many := blocked a hp u (by omega) fun k => (free k).elim
  have other : 31-p ∈ b.2 := List.count_pos_iff.mp (by omega)
  have first := blocked o other (by omega) (by omega) fun k => (clear k).elim
  rw [show 31-(31-p)=p by omega] at first
  exact ⟨first,many⟩

theorem no_blots (a : ¬mobile b) (o : ¬mobile b.swap)
    (free : 25 ∉ b.1) (clear : 25 ∉ b.2) : solid b.1 := by
  intro q l u e
  have h := (paired a o free clear (p:=q) (List.count_pos_iff.mp (by omega)) l u).1
  omega

theorem neither (v : Valid n b) (a : ¬mobile b) (o : ¬mobile b.swap)
    (free : 25 ∉ b.1) (clear : 25 ∉ b.2) (live : active b.1) :
    lowers b 3 ∨ lowers b.swap 3 := by
  obtain ⟨p,hp,pos,far⟩ := farthest live
  have up := v.2.2.1 p hp
  have hi : p ≤ 24 := by have ne : p ≠ 25 := fun e => free (e ▸ hp); omega
  have lo : 6 < p := by
    apply Nat.lt_of_not_le
    intro small
    apply a
    refine ⟨p,by decide,by decide,hp,pos,up,fun h => (free h).elim,?_⟩
    rw [if_neg (Nat.not_lt.mpr small)]
    exact ⟨fun i h => Nat.le_trans (far _ h) small,.inr far⟩
  obtain ⟨first,second⟩ := paired a o free clear hp lo hi
  by_cases bad : 25-(p-3) ∈ b.2
  · have q : 31-p ∈ b.2 := List.count_pos_iff.mp (by omega)
    have empty : 25-(31-p-3) ∉ b.1 := by
      have h := (valid_swap v).2.2.2.2 _ bad (by omega) (by omega)
      rw [show 31-p-3=25-(p-3) by omega]; exact h
    exact .inr (stack (b:=b.swap)
      (move3 q (by omega) (by omega) (fun h => (clear h).elim) empty)
      second (by omega) (.inr (.inr ⟨clear,no_blots a o free clear⟩)))
  · exact .inl (stack (move3 hp (by omega) up (fun h => (free h).elim) bad)
      first (by omega) (.inr (.inr ⟨free,no_blots o a clear free⟩)))

#print axioms neither
end DoubleSix.Rules.Stride
