import DoubleSix.Replay
namespace DoubleSix.Bear

def pips (s : Side) := s.1 + s.2

theorem twice_progress {s t : Side} {d e : Nat} (hs : legal s) (hd : 0 < d)
    (he : 0 < e) (h : t ∈ twice s d e) :
    legal t ∧ (s.2 = 0 ∧ t.2 = 0 ∨ pips t < pips s) := by
  obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp h
  obtain ⟨lu,pu⟩ := step_progress hs hd hu
  obtain ⟨lt,pt⟩ := step_progress lu he ht
  unfold pips
  unfold legal at *
  exact ⟨lt, by omega⟩

theorem ends_progress {s t : Side} {r : Nat × Nat} (hs : live s)
    (hr : r ∈ rolls) (h : t ∈ ends s r.1 r.2) :
    legal t ∧ pips t < pips s := by
  have hd : 0 < r.1 ∧ 0 < r.2 := by
    have aux : ∀ u ∈ rolls, 0 < u.1 ∧ 0 < u.2 := by decide +kernel
    exact aux r hr
  unfold ends at h
  split at h
  · obtain ⟨u,hu,ht⟩ := List.mem_flatMap.mp h
    obtain ⟨lu,pu⟩ := twice_progress hs.1 hd.1 hd.1 hu
    obtain ⟨lt,pt⟩ := twice_progress lu hd.1 hd.1 ht
    unfold pips at *
    unfold live legal at hs
    unfold legal at *
    exact ⟨lt, by omega⟩
  · rcases List.mem_append.mp h with h|h
    · obtain ⟨lt,p⟩ := twice_progress hs.1 hd.1 hd.2 h
      exact ⟨lt,p.resolve_left (fun h => Nat.ne_of_gt hs.2 h.1)⟩
    · obtain ⟨lt,p⟩ := twice_progress hs.1 hd.2 hd.1 h
      exact ⟨lt,p.resolve_left (fun h => Nat.ne_of_gt hs.2 h.1)⟩

theorem ends_nonempty (s : Side) (d e : Nat) : ends s d e ≠ [] := by
  have someStep (a : Side) (i : Nat) : ∃ b, b ∈ step a i := by
    unfold step
    split <;> exact ⟨_,List.mem_cons_self⟩
  have someTwo (a : Side) (i j : Nat) : ∃ b, b ∈ twice a i j := by
    obtain ⟨u,hu⟩ := someStep a i
    obtain ⟨b,hb⟩ := someStep u j
    exact ⟨b,List.mem_flatMap.mpr ⟨u,hu,hb⟩⟩
  intro h
  obtain ⟨u,hu⟩ := someTwo s d e
  unfold ends at h
  split at h
  · subst e
    obtain ⟨b,hb⟩ := someTwo u d d
    have m : b ∈ (twice s d d).flatMap (fun t => twice t d d) :=
      List.mem_flatMap.mpr ⟨u,hu,hb⟩
    rw [h] at m
    contradiction
  · have m := List.mem_append_left (twice s e d) hu
    rw [h] at m
    contradiction

/-- The sentinel in the minimum cannot create a fictitious continuation. -/
theorem min_spec (l : List Side) (f : Side → Nat) (hne : l ≠ [])
    (hc : ∀ a ∈ l, f a ≤ scale) :
    ∃ a ∈ l, f a = (l.map f).foldr min scale ∧ ∀ b ∈ l, f a ≤ f b := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    have ha := hc a (by simp)
    by_cases h : l = []
    · subst l
      exact ⟨a, by simp [Nat.min_eq_left ha]⟩
    obtain ⟨b,hb,hm,hmin⟩ := ih h (fun x hx => hc x (List.mem_cons_of_mem a hx))
    simp only [List.map_cons, List.foldr_cons, ← hm]
    by_cases hab : f a ≤ f b
    · refine ⟨a, List.mem_cons_self, (Nat.min_eq_left hab).symm, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact Nat.le_refl _
      · exact Nat.le_trans hab (hmin x hx)
    · have hba := Nat.le_of_not_ge hab
      refine ⟨b, List.mem_cons_of_mem a hb, (Nat.min_eq_right hba).symm, ?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact hba
      · exact hmin x hx

def Valid (v : Values) : Prop :=
  (∀ a, live a → v a (0,0) = 0) ∧
  ∀ a b, live a → live b →
    36 * v a b + (rolls.map (best v a b)).sum = 36 * scale ∧ v a b ≤ scale

theorem valid : Valid table := by
  refine ⟨fun a h => empty a ((playing_iff a).mpr h), ?_⟩
  intro a b ha hb
  exact of_decide_eq_true (replay a ((playing_iff a).mpr ha) b ((playing_iff b).mpr hb))

theorem zero_or_live (c : Side) (hc : legal c) : c = (0,0) ∨ live c := by
  rcases c with ⟨x,y⟩
  simp only [Prod.mk.injEq,live,legal] at *
  omega

theorem optimal_endpoint {v : Values} (hv : Valid v) {a b : Side} {r : Nat × Nat}
    (ha : live a) (hb : live b) (hr : r ∈ rolls) :
    ∃ c ∈ ends a r.1 r.2, v b c = best v a b r ∧
      ∀ t ∈ ends a r.1 r.2, v b c ≤ v b t := by
  apply min_spec _ (v b) (ends_nonempty _ _ _)
  intro t ht
  rcases zero_or_live t (ends_progress ha hr ht).1 with rfl|h
  · rw [hv.1 b hb]; exact Nat.zero_le _
  · exact (hv.2 b t hb h).2

theorem unique {v w : Values} (hv : Valid v) (hw : Valid w) (a b : Side)
    (ha : live a) (hb : legal b) : v a b = w a b := by
  suffices ∀ n : Nat, ∀ x y, live x → legal y → pips x + pips y < n → v x y = w x y from
    this _ a b ha hb (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro x y hx hy h
    rcases zero_or_live y hy with rfl|ly
    · rw [hv.1 x hx, hw.1 x hx]
    have eq : rolls.map (best v x y) = rolls.map (best w x y) := by
      apply List.map_congr_left
      intro r hr
      have eq' : (ends x r.1 r.2).map (v y) = (ends x r.1 r.2).map (w y) := by
        apply List.map_congr_left
        intro z hz
        obtain ⟨lz,pz⟩ := ends_progress hx hr hz
        exact ih y z ly lz (by omega)
      unfold best
      rw [eq']
    have ev := (hv.2 x y hx ly).1
    have ew := (hw.2 x y hx ly).1
    rw [eq] at ev
    omega

#print axioms valid
#print axioms optimal_endpoint
#print axioms unique
end DoubleSix.Bear
