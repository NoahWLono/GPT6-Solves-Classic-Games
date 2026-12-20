import DoubleSix.Forcing

/-! The whole non-contact domain. A player's move is independent of
the opponent here. Free steps include all six-point bear-off moves. -/
namespace DoubleSix.Rules.Race

def apart (b : Board) := ∀ p ∈ b.1, ∀ q ∈ b.2, p+q ≤ 24

def permitted (a : Side) (d p : Nat) := p ∈ a ∧ 0 < p ∧
  (d < p ∨ (∀ r ∈ a, r ≤ 6) ∧ (p=d ∨ ∀ r ∈ a, r ≤ p))

def advance (a : Side) (d p : Nat) : Side := (p-d)::a.erase p

def die (d : Nat) := 1 ≤ d ∧ d ≤ 6

variable {b z : Board} {n p d e : Nat} {ds : List Nat} {tr : Path}

theorem exchange (a : apart b) : apart b.swap := by
  intro p hp q hq
  simpa [Nat.add_comm] using a q hq p hp

theorem independence (v : Valid n b) (a : apart b) (o : active b.2) (h : die d) :
    Allows b d p ↔ permitted b.1 d p := by
  obtain ⟨q,hq,_⟩ := o
  have unbarred : 25 ∉ b.1 := fun k => by have := a _ k _ hq; omega
  have empty (hp : p ∈ b.1) : 25-(p-d) ∉ b.2 := by
    intro m
    have := a p hp _ m
    omega
  constructor
  · rintro ⟨_,_,hp,lo,_,_,l⟩
    exact ⟨hp,lo,by split at l; exact .inl (by assumption); exact .inr l⟩
  · rintro ⟨hp,lo,hp'⟩
    refine ⟨h.1,h.2,hp,lo,v.2.2.1 _ hp,fun m => (unbarred m).elim,?_⟩
    split
    · rw [List.count_eq_zero.mpr (empty hp)];decide
    · rename_i l; exact hp'.resolve_left l

theorem no_hit (a : apart b) (h : Allows b d p) :
    applyStep b d p = (advance b.1 d p,b.2) := by
  have nope : ¬blot b d p := by
    rintro ⟨_,hit⟩
    have mem := List.count_pos_iff.mp (show 0 < b.2.count (25-(p-d)) by omega)
    have := a p h.2.2.1 _ mem
    omega
  simp [applyStep,nope,advance]

theorem stays (a : apart b) (h : Allows b d p) : apart (applyStep b d p) := by
  rw [no_hit a h]
  intro i hi q hq
  rcases List.mem_cons.mp hi with rfl|m
  · have := a p h.2.2.1 q hq; omega
  · exact a i (List.mem_of_mem_erase m) q hq

theorem continuation (h : Prefix b ds tr z) (a : apart b) : apart z ∧ z.2=b.2 := by
  induction h with
  | nil => exact ⟨a,rfl⟩
  | more allow _ ih =>
    obtain ⟨sep,eq⟩ := ih (stays a allow)
    exact ⟨sep,by rw [eq,no_hit a allow]⟩

theorem can (v : Valid n b) (a : apart b) (l : active b.1) (o : active b.2)
    (h : die d) : ∃ p, Allows b d p := by
  obtain ⟨p,hp,pos,far⟩ := farthest l
  refine ⟨p,(independence v a o h).mpr ⟨hp,pos,?_⟩⟩
  by_cases gt : d<p
  · exact .inl gt
  · exact .inr ⟨fun r hr => Nat.le_trans (far _ hr) (Nat.le_trans (Nat.le_of_not_gt gt) h.2),.inr far⟩

theorem enough (h : Prefix b ds tr z) : tr.length ≤ ds.length := by
  induction h with
  | nil => simp
  | more _ _ ih => simpa using ih

theorem face (hd : die d) (he : die e) (h : ds ∈ orders d e) :
    ∀ i ∈ ds, die i := by
  unfold orders at h
  split at h
  · simp at h; subst ds; simpa using hd
  · simp at h; rcases h with rfl|rfl <;> simp [hd,he]

theorem grow (v : Valid n b) (a : apart b) (o : active b.2) (l : active z.1)
    (h : Prefix b ds tr z) (f : ∀ d ∈ ds, die d) (short : tr.length < ds.length) :
    ∃ t w, Prefix b ds t w ∧ tr.length < t.length := by
  induction h with
  | nil b ds =>
    cases ds with
    | nil => simp at short
    | cons d ds =>
      obtain ⟨p,allow⟩ := can v a l o (f d List.mem_cons_self)
      exact ⟨_,_,.more allow (.nil _ _),by simp⟩
  | more allow _ ih =>
    obtain ⟨t,w,pr,gt⟩ := ih (preserve v allow) (stays a allow)
      (by rw [no_hit a allow]; exact o) l (fun i hi => f i (List.mem_cons_of_mem _ hi))
      (by simpa using short)
    exact ⟨_,_,.more allow pr,by simpa⟩

theorem uses {r : Result} (v : Valid n b) (a : apart b) (o : active b.2)
    (hd : die d) (he : die e) (m : r ∈ moves b d e) :
    ∃ ds ∈ orders d e, Prefix b ds r.1 r.2 ∧
      (r.1.length=ds.length ∨ ¬active r.2.1) := by
  obtain ⟨⟨ds,mem,pr⟩,all⟩ := (moves_iff _ _ _ _).mp m
  refine ⟨ds,mem,pr,?_⟩
  by_cases live : active r.2.1
  · left
    have le := enough pr
    apply Nat.le_antisymm le
    apply Nat.le_of_not_lt
    intro short
    obtain ⟨t,w,p,lt⟩ := grow v a o live pr (face hd he mem) short
    exact Nat.not_le_of_lt lt (all (t,w) ⟨ds,mem,p⟩).1
  · exact .inr live

theorem erase_sum (f : Nat → Nat) {s : Side} (h : p ∈ s) :
    (s.map f).sum=f p+((s.erase p).map f).sum := by
  induction s with
  | nil => contradiction
  | cons k l ih =>
    by_cases e : k=p
    · subst k; simp
    · have eq := ih ((List.mem_cons.mp h).resolve_left (Ne.symm e))
      simp [List.erase_cons,e] at *
      omega

theorem step_pips (a : apart b) (h : Allows b d p) :
    (applyStep b d p).1.sum < b.1.sum := by
  have e := erase_sum id h.2.2.1
  simp at e
  have hd := h.1
  have pos := h.2.2.2.1
  rw [no_hit a h]
  simp only [advance,List.sum_cons]
  omega

theorem pip_drop (a : apart b) (h : Prefix b ds tr z) : z.1.sum + tr.length ≤ b.1.sum := by
  induction h with
  | nil => simp
  | more allow _ ih =>
    have k := ih (stays a allow)
    have decrease := step_pips a allow
    rw [List.length_cons]; omega

#print axioms uses
end DoubleSix.Rules.Race
