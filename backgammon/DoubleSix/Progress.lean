import DoubleSix.Potential

namespace DoubleSix.Rules
instance (d : Nat) : Decidable (progressDie d) := by unfold progressDie; infer_instance

def active (s : Side) : Prop := ∃ p ∈ s, 0 < p
def ready (b : Board) : Prop := ∃ d, progressDie d ∧ ∃ p, Allows b d p
def good (b : Board) : Prop := 25 ∈ b.1 → 25 ∈ b.2 → ready b ∨ ready b.swap

theorem valid_swap {n : Nat} {b : Board} (v : Valid n b) : Valid n b.swap := by
  obtain ⟨l,r,c,d,f⟩ := v
  refine ⟨r,l,d,c,?_⟩
  intro p hp pos lt h
  have z := f _ h (by omega) (by omega)
  rw [show 25-(25-p)=p by omega] at z
  exact z hp

theorem farthest {s : Side} (a : active s) :
    ∃ p ∈ s, 0 < p ∧ ∀ q ∈ s, q ≤ p := by
  obtain ⟨q,hq,pos⟩ := a
  cases h : s.max? with
  | none =>
    have := List.max?_eq_none_iff.mp h
    subst s; contradiction
  | some p =>
    obtain ⟨hp,m⟩ := (List.max?_eq_some_iff Nat.le_refl
      (by intros; omega) (by intros; omega)).mp h
    exact ⟨p,hp,Nat.lt_of_lt_of_le pos (m q hq),m⟩

theorem unbarred_opponent {n : Nat} {b : Board}
    (v : Valid n b) (a : active b.1) (nb : 25 ∉ b.2) : ready b ∨ ready b.swap := by
  obtain ⟨_,_,bound,_,disj⟩ := v
  obtain ⟨p,hp,pos,far⟩ := farthest a
  have lim := bound _ hp
  have bar : 25 ∈ b.1 → p=25 := fun h => Nat.le_antisymm lim (far _ h)
  by_cases low : p ≤ 6
  · left
    refine ⟨6,by decide,p,by decide,by decide,hp,pos,lim,bar,?_⟩
    rw [if_neg (Nat.not_lt.mpr low)]
    exact ⟨fun q hq => Nat.le_trans (far _ hq) (by omega),.inr far⟩
  by_cases three : b.2.count (25-(p-3)) ≤ 1
  · left
    exact ⟨3,by decide,p,by decide,by decide,hp,pos,lim,bar,by rw [if_pos (by omega)]; exact three⟩
  by_cases six : b.2.count (25-(p-6)) ≤ 1
  · left
    exact ⟨6,by decide,p,by decide,by decide,hp,pos,lim,bar,by rw [if_pos (by omega)]; exact six⟩
  right
  have x : 25-(p-6) ∈ b.2 := List.count_pos_iff.mp (by omega)
  have y : 25-(p-3) ∈ b.2 := List.count_pos_iff.mp (by omega)
  have free : p-3 ∉ b.1 := fun h => disj _ h (by omega) (by omega) y
  refine ⟨3,by decide,25-(p-6),by decide,by decide,x,by omega,by omega,
    fun h => False.elim (nb h),?_⟩
  rw [if_pos (by omega),show 25-(25-(p-6)-3)=p-3 by omega]
  exact Nat.le_trans (Nat.le_of_eq (List.count_eq_zero.mpr free)) (by decide)

theorem can_progress {n : Nat} {b : Board} (v : Valid n b) (a : active b.1)
    (o : active b.2) (g : good b) : ready b ∨ ready b.swap := by
  by_cases h : 25 ∈ b.2
  · by_cases j : 25 ∈ b.1
    · exact g j h
    · exact (unbarred_opponent (valid_swap v) o j).symm
  · exact unbarred_opponent v a h

theorem repeatable {b : Board} {d p : Nat} (a : Allows b d p)
    (bar : 25 ∈ (applyStep b d p).1) :
    Allows (applyStep b d p) d 25 := by
  obtain ⟨hd,ld,hp,_,lim,priority,legal⟩ := a
  have before : 25 ∈ b.1 := by
    rcases List.mem_cons.mp bar with h|h
    · omega
    · exact List.mem_of_mem_erase h
  have : p = 25 := priority before
  subst p
  rw [if_pos (by omega)] at legal
  refine ⟨hd,ld,bar,by decide,by decide,fun _ => rfl,?_⟩
  rw [if_pos (by omega)]
  simp only [applyStep]
  split
  · have ne : 25 ≠ 25-(25-d) := by omega
    simp [List.count_cons,ne,Ne.symm ne,List.count_erase_self]
    omega
  · exact legal

theorem good_prefix {b z : Board} {ds : List Nat} {tr : Path}
    (h : Prefix b ds tr z) (ev : ∀ d ∈ ds, progressDie d) (g : good b) : good z := by
  induction h with
  | nil => exact g
  | more a _ ih =>
    exact ih (fun i hi => ev i (List.mem_cons_of_mem _ hi))
      (fun h _ => .inl ⟨_,ev _ List.mem_cons_self,25,repeatable a h⟩)

theorem must_play {b : Board} {r : Result} {d e p : Nat}
    (h : r ∈ moves b d e) (a : Allows b d p) : 0 < r.1.length := by
  have ex : ∃ ds, d::ds ∈ orders d e := by
    unfold orders
    split
    · exact ⟨_,List.mem_cons_self⟩
    · exact ⟨_,List.mem_cons_self⟩
  obtain ⟨ds,hds⟩ := ex
  have c : candidate b d e ([(d,p)],applyStep b d p) :=
    ⟨_,hds,.more a (.nil _ _)⟩
  exact (((moves_iff _ _ _ _).mp h).2 _ c).1

theorem forced_drop {b : Board} {r : Result} {d e p : Nat}
    (h : r ∈ moves b d e) (a : Allows b d p) (hd : progressDie d) (he : progressDie e) :
    total r.2.swap < total b := by
  have x := progress_turn h hd he
  have y := must_play h a
  omega

#print axioms can_progress
#print axioms good_prefix
#print axioms forced_drop
end DoubleSix.Rules
