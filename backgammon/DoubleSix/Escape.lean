import DoubleSix.Forcing

namespace DoubleSix.Rules

def unlocked (b : Board) : Prop :=
  25 ∈ b.1 → 25 ∈ b.2 → (∃ d, Allows b d 25) ∨ (∃ d, Allows b.swap d 25)

theorem entry_previous {b : Board} {d p : Nat} (a : Allows b d p)
    (h : 25 ∈ (applyStep b d p).1) : 25 ∈ b.1 := by
  obtain ⟨hd,_,_,_,lim,_,_⟩ := a
  rcases List.mem_cons.mp h with eq|hm
  · omega
  · exact List.mem_of_mem_erase hm

theorem bar_previous {b z : Board} {ds : List Nat} {tr : Path}
    (h : Prefix b ds tr z) (bar : 25 ∈ z.1) : 25 ∈ b.1 := by
  induction h with
  | nil => exact bar
  | more a _ ih => exact entry_previous a (ih bar)

theorem prefix_unlocked {b z : Board} {ds : List Nat} {tr : Path}
    (h : Prefix b ds tr z) (u : unlocked b) : unlocked z := by
  induction h with
  | nil => exact u
  | more a _ ih => exact ih (fun bar _ => .inl ⟨_,repeatable a bar⟩)

theorem turn_unlocked {b : Board} {d e : Nat} {r : Result}
    (h : r ∈ moves b d e) (u : unlocked b) : unlocked r.2.swap := by
  obtain ⟨_,_,p⟩ := ((moves_iff _ _ _ _).mp h).1
  exact fun a c => (prefix_unlocked p u c a).symm

theorem entry_run {b z : Board} {ds : List Nat} {tr : Path} {d : Nat}
    (h : Prefix b ds tr z) (same : ∀ x ∈ ds, x=d)
    (allow : Allows b d 25) (bar : 25 ∈ z.1) :
    Allows z d 25 ∧ b.1.count 25 = z.1.count 25 + tr.length ∧
    (tr.length < ds.length → ∃ t w, Prefix b ds t w ∧ tr.length < t.length) := by
  induction h with
  | nil b ds =>
    refine ⟨allow,rfl,?_⟩
    intro lt
    cases ds with
    | nil => simp at lt
    | cons x ds =>
      have := same x List.mem_cons_self
      subst x
      exact ⟨_,_,.more allow (.nil _ _),by simp⟩
  | @more b x p ds tr z a t ih =>
    have hm := bar_previous t bar
    have pc := a.2.2.2.2.2.1 (entry_previous a hm)
    have dc := same x List.mem_cons_self
    subst x p
    obtain ⟨openZ,countZ,longer⟩ := ih (fun i hi => same i (List.mem_cons_of_mem _ hi))
      (repeatable a hm) bar
    refine ⟨openZ,?_,?_⟩
    · have nd : 25-d ≠ 25 := by have := a.1; omega
      have pos := List.count_pos_iff.mpr a.2.2.1
      simp [applyStep,List.count_cons,nd,List.count_erase_self] at countZ
      rw [List.length_cons]
      omega
    · simp only [List.length_cons,Nat.succ_lt_succ_iff]
      intro lt
      obtain ⟨q,w,hq,le⟩ := longer lt
      exact ⟨_,_,.more a hq, by simpa⟩

theorem four_entries {b : Board} {r : Result} {d : Nat}
    (h : r ∈ moves b d d) (allow : Allows b d 25) (bar : 25 ∈ r.2.1) :
    Allows r.2 d 25 ∧ r.2.1.count 25 + 4 ≤ b.1.count 25 := by
  obtain ⟨⟨ds,hd,hp⟩,maximal⟩ := (moves_iff _ _ _ _).mp h
  simp [orders] at hd
  subst ds
  obtain ⟨lane,c,more⟩ := entry_run hp (by simp) allow bar
  have len : 4 ≤ r.1.length := by
    apply Classical.byContradiction
    intro lt
    obtain ⟨q,w,t,l⟩ := more (Nat.lt_of_not_ge lt)
    have bound := (maximal (q,w) ⟨_,by simp [orders],t⟩).1
    change q.length ≤ _ at bound
    omega
  exact ⟨lane,by omega⟩

theorem stuck {b : Board} (h : ¬good b) :
    25 ∈ b.1 ∧ 25 ∈ b.2 ∧ ¬ready b ∧ ¬ready b.swap := by
  unfold good at h
  simp only [Classical.not_imp,not_or] at h
  exact h

theorem escape {b : Board} {d n : Nat} (v : Valid 15 b) (lane : Allows b d 25)
    (hc : b.1.count 25 ≤ 4*n) : Forces (5402+2*n) b := by
  induction n generalizing b with
  | zero =>
    have := List.count_pos_iff.mpr lane.2.2.1
    omega
  | succ n ih =>
    rw [show 5402 + 2*(n+1)=5402+2*n+1+1 by omega]
    refine .step d ⟨lane.1,lane.2.1⟩ ?_
    intro r hr
    have vz := turn_valid v hr
    by_cases g : good r.2
    · exact (force_good (valid_swap vz) (swap_good g)).weaken (2*n+1)
    obtain ⟨bar,_,_,no⟩ := stuck g
    obtain ⟨next,down⟩ := four_entries hr lane bar
    refine .step 2 (by decide) ?_
    intro t ht
    rw [still no t ht,Prod.swap_swap]
    exact ih vz next (by omega)

/-- Uniform forced termination from every statically valid unlocked board. -/
theorem force_all {b : Board} (v : Valid 15 b) (u : unlocked b) : Forces 5411 b := by
  by_cases g : good b
  · exact (force_good v g).weaken 9
  obtain ⟨bar,bar',no,_⟩ := stuck g
  rcases u bar bar' with ⟨d,a⟩|⟨d,a⟩
  · have h : b.1.count 25 ≤ 4*4 := by
      have l : b.1.count 25 ≤ b.1.length := List.count_le_length
      rw [v.1] at l
      omega
    exact (escape v a h).weaken 1
  · refine .step 2 (by decide) ?_
    intro r hr
    rw [still no r hr]
    apply escape (n:=4) (valid_swap v) a
    have l : b.2.count 25 ≤ b.2.length := List.count_le_length
    rw [v.2.1] at l
    exact Nat.le_trans l (by decide)

#print axioms force_all
end DoubleSix.Rules
