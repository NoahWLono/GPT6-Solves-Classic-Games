import HistoryRefinement

namespace ClassicGames.History

open ClassicGames.Retrograde

variable {Position : Type} [DecidableEq Position]

structure FreshEnough (rank : Position → Nat) (s : State Position) : Prop where
  unique : (s.current :: s.prior).Nodup
  higher : ∀ p, p ∈ s.prior → rank s.current < rank p
  slack : s.quiet + rank s.current < quietLimit

omit [DecidableEq Position] in
theorem fresh_init (rank : Position → Nat) (p : Position) (h : rank p < quietLimit) :
    FreshEnough rank (initial p) where
  unique := by simp [initial]
  higher := by simp [initial]
  slack := by simpa [initial] using h

omit [DecidableEq Position] in
theorem fresh_next {rank : Position → Nat} {s : State Position}
    (ok : FreshEnough rank s) (p : Position) (progress : Bool)
    (down : rank p < rank s.current) : FreshEnough rank (next s p progress) := by
  cases progress with
  | true =>
    have hslack := ok.slack
    exact fresh_init rank p (by omega)
  | false =>
    have higher : ∀ t, t ∈ s.current :: s.prior → rank p < rank t := by
      intro t ht
      rw [List.mem_cons] at ht
      cases ht with
      | inl e => simpa [e] using down
      | inr h => exact Nat.lt_trans down (ok.higher t h)
    have hn : p ∉ s.current :: s.prior := by
      intro h
      exact (Nat.lt_irrefl _) (higher p h)
    constructor
    · exact List.nodup_cons.mpr ⟨hn, ok.unique⟩
    · exact higher
    · change min quietLimit (s.quiet + 1) + rank p < quietLimit
      have hs := ok.slack
      omega

theorem filter_singleton_length_lt_two (p : Position) (l : List Position)
    (distinct : l.Nodup) : (l.filter (· = p)).length < 2 := by
  induction l with
  | nil => simp
  | cons a tail ih =>
    obtain ⟨ha, hu⟩ := List.nodup_cons.mp distinct
    by_cases he : a = p
    · subst a
      have hnil : tail.filter (· = p) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro t ht
        have hn : t ≠ p := by
          intro hx
          subst t
          exact ha ht
        simp [hn]
      simp [hnil]
    · simpa [he] using ih hu

theorem no_claim_when_fresh (m : BoardMoves Position) {rank : Position → Nat}
    {s : State Position} (ok : FreshEnough rank s) : ¬ available m s := by
  intro hc
  cases hc with
  | inl h => have hs := ok.slack; omega
  | inr h =>
    obtain ⟨p, _, hr⟩ := h
    have hn := filter_singleton_length_lt_two p _ ok.unique
    unfold repetition at hr
    omega

omit [DecidableEq Position] in
@[simp] theorem next_current (s : State Position) (p : Position) (b : Bool) :
    (next s p b).current = p := by cases b <;> rfl

/-- Decisive board certificate rows with rank below the quiet limit
remain decisive from a fresh history. More generally, an older history
is allowed if its recorded positions were all distinct and had greater
rank, and its quiet counter leaves room for the remaining rank budget.
A blocked or captured board remains a loss without a draw option. -/
theorem fresh_labels_force (m : BoardMoves Position) (c : Table Position)
    (valid : Valid (boardArena m) c) (s : State Position) (g : Goal)
    (ok : FreshEnough c.rank s) (hs : c.label s.current = g.value) :
    Forces (fullArena m) g (some s) := by
  cases ht : (boardArena m).terminal s.current with
  | some v =>
    change (fullArena m).terminal (some s) = some v at ht
    have he := valid.terminal s.current v ht
    exact Forces.terminal (ht.trans (congrArg some (he.symm.trans hs)))
  | none =>
    have hnt : (fullArena m).terminal (some s) = none := ht
    cases g with
    | win =>
      obtain ⟨p, hm, hl, hd⟩ := valid.win s.current ht hs
      obtain ⟨pb, hp, rfl⟩ := List.mem_map.mp hm
      exact Forces.winStep hnt (lift_board_edge m s pb hp)
        (fresh_labels_force m c valid (next s pb.1 pb.2) .loss
          (fresh_next ok _ _ hd)
          (by cases pb.2 <;> exact hl))
    | loss =>
      apply Forces.lossStep hnt
      intro t hm
      cases t with
      | none =>
        have hnc := no_claim_when_fresh m ok
        by_cases hempty : (m s.current).isEmpty = true
        · simp [fullArena, fullMoves, hempty] at hm
        · have hb : (m s.current).isEmpty = false := by
            cases hh : (m s.current).isEmpty <;> simp_all
          simp [fullArena, fullMoves, hb, hnc, List.mem_map] at hm
      | some y =>
        obtain ⟨pb, hp, rfl⟩ := full_some_edge m hm
        obtain ⟨hl, hd⟩ := valid.loss s.current ht hs pb.1
          (List.mem_map.mpr ⟨pb, hp, rfl⟩)
        exact fresh_labels_force m c valid (next s pb.1 pb.2) .win
          (fresh_next ok _ _ hd) (by cases pb.2 <;> exact hl)
termination_by c.rank s.current
decreasing_by
  all_goals simp only [next_current]; assumption

theorem fresh_classification (m : BoardMoves Position) (c : Table Position)
    (valid : Valid (boardArena m) c) (p : Position)
    (bound : c.label p ≠ .draw → c.rank p < quietLimit) :
    (c.label p = .win ↔ Forces (fullArena m) .win (some (initial p))) ∧
    (c.label p = .loss ↔ Forces (fullArena m) .loss (some (initial p))) ∧
    (c.label p = .draw ↔
      ¬ Forces (fullArena m) .win (some (initial p)) ∧
      ¬ Forces (fullArena m) .loss (some (initial p))) := by
  have forward (g : Goal) (hv : c.label p = g.value) :
      Forces (fullArena m) g (some (initial p)) := by
    have hneq : c.label p ≠ .draw := by
      rw [hv]
      cases g <;> decide
    exact fresh_labels_force m c valid (initial p) g (fresh_init c.rank p (bound hneq)) hv
  have backward (g : Goal) (hf : Forces (fullArena m) g (some (initial p))) :
      c.label p = g.value := by
    obtain ⟨s, eq, hboard⟩ := history_forces_board m hf
    cases eq
    exact forces_agree valid hboard
  refine ⟨⟨forward .win, backward .win⟩, ⟨forward .loss, backward .loss⟩, ?_⟩
  constructor
  · intro he
    constructor
    · intro h
      have hc := backward .win h
      simp [he, Goal.value] at hc
    · intro h
      have hc := backward .loss h
      simp [he, Goal.value] at hc
  · intro h
    cases hv : c.label p with
    | win => exact False.elim (h.1 (forward .win hv))
    | loss => exact False.elim (h.2 (forward .loss hv))
    | draw => rfl

end ClassicGames.History

#print axioms ClassicGames.History.fresh_labels_force

#print axioms ClassicGames.History.fresh_classification
