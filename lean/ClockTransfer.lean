import FreshTransfer

namespace ClassicGames.History

open ClassicGames.Retrograde

variable {Position : Type} [DecidableEq Position]

structure QuietFresh (rank lead : Position → Nat) (s : State Position) : Prop where
  unique : (s.current :: s.prior).Nodup
  higher : ∀ p, p ∈ s.prior → rank s.current < rank p
  slack : s.quiet + lead s.current < quietLimit

/-- Rank controls repetition and termination. Lead separately bounds how
    many consecutive quiet plies this certificate policy can choose or face
    before progress or termination; it need not bound total game length. -/
structure ClockPlan (m : BoardMoves Position) (c : Table Position)
    (lead : Position → Nat) : Prop where
  safe : ∀ p, c.label p ≠ .draw → lead p < quietLimit
  winStep : ∀ p, (boardArena m).terminal p = none → c.label p = .win →
    ∃ pb, pb ∈ m p ∧ c.label pb.1 = .loss ∧ c.rank pb.1 < c.rank p ∧
      (pb.2 = true ∨ lead pb.1 + 1 ≤ lead p)
  lossStep : ∀ p, (boardArena m).terminal p = none → c.label p = .loss →
    ∀ pb, pb ∈ m p → c.label pb.1 = .win ∧ c.rank pb.1 < c.rank p ∧
      (pb.2 = true ∨ lead pb.1 + 1 ≤ lead p)

omit [DecidableEq Position] in
theorem quietInitial (rank lead : Position → Nat) (p : Position) (h : lead p < quietLimit) :
    QuietFresh rank lead (initial p) where
  unique := by simp [initial]
  higher := by simp [initial]
  slack := by simpa [initial] using h

omit [DecidableEq Position] in
theorem quietNext {rank lead : Position → Nat} {s : State Position}
    (ok : QuietFresh rank lead s) (p : Position) (b : Bool)
    (down : rank p < rank s.current) (safe : lead p < quietLimit)
    (budget : b = true ∨ lead p + 1 ≤ lead s.current) :
    QuietFresh rank lead (next s p b) := by
  cases b with
  | true => exact quietInitial rank lead p safe
  | false =>
    have higher : ∀ t, t ∈ s.current :: s.prior → rank p < rank t := by
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact down
      · exact Nat.lt_trans down (ok.higher t ht)
    have hn : p ∉ s.current :: s.prior := by
      intro h
      exact (Nat.lt_irrefl _) (higher p h)
    refine ⟨List.nodup_cons.mpr ⟨hn,ok.unique⟩, higher, ?_⟩
    change min quietLimit (s.quiet + 1) + lead p < quietLimit
    have hs := ok.slack
    have hs' : lead p + 1 ≤ lead s.current := by simpa using budget
    omega

theorem noClaimQuiet (m : BoardMoves Position) {rank lead : Position → Nat}
    {s : State Position} (ok : QuietFresh rank lead s) : ¬ available m s := by
  intro hc
  cases hc with
  | inl h => have hs := ok.slack; omega
  | inr h =>
    obtain ⟨p, _, hr⟩ := h
    have hn := filter_singleton_length_lt_two p _ ok.unique
    unfold repetition at hr
    omega

theorem clock_policy_forces_of_terminals (m : BoardMoves Position) (c : Table Position)
    (terminalAgrees : ∀ p v, c.label p ≠ .draw →
      (boardArena m).terminal p = some v → c.label p = v) (lead : Position → Nat)
    (plan : ClockPlan m c lead) (s : State Position) (g : Goal)
    (ok : QuietFresh c.rank lead s) (hs : c.label s.current = g.value) :
    Forces (fullArena m) g (some s) := by
  cases ht : (boardArena m).terminal s.current with
  | some v =>
    change (fullArena m).terminal (some s) = some v at ht
    have hne : c.label s.current ≠ .draw := by rw [hs]; cases g <;> decide
    have he := terminalAgrees s.current v hne ht
    exact Forces.terminal (ht.trans (congrArg some (he.symm.trans hs)))
  | none =>
    have hnt : (fullArena m).terminal (some s) = none := ht
    cases g with
    | win =>
      obtain ⟨pb, hp, hl, hd, hb⟩ := plan.winStep s.current ht hs
      have hsafe := plan.safe pb.1 (by simp [hl])
      exact Forces.winStep hnt (lift_board_edge m s pb hp)
        (clock_policy_forces_of_terminals m c terminalAgrees lead plan (next s pb.1 pb.2) .loss
          (quietNext ok _ _ hd hsafe hb)
          (by simp [hl]; rfl))
    | loss =>
      apply Forces.lossStep hnt
      intro t hm
      cases t with
      | none =>
        have hnc := noClaimQuiet m ok
        by_cases hempty : (m s.current).isEmpty = true
        · simp [fullArena, fullMoves, hempty] at hm
        · have hb : (m s.current).isEmpty = false := by
            cases hh : (m s.current).isEmpty <;> simp_all
          simp [fullArena, fullMoves, hb, hnc, List.mem_map] at hm
      | some y =>
        obtain ⟨pb, hp, rfl⟩ := full_some_edge m hm
        obtain ⟨hl, hd, hb⟩ := plan.lossStep s.current ht hs pb hp
        have hsafe := plan.safe pb.1 (by simp [hl])
        exact clock_policy_forces_of_terminals m c terminalAgrees lead plan (next s pb.1 pb.2) .win
          (quietNext ok _ _ hd hsafe hb) (by simp [hl]; rfl)
termination_by c.rank s.current
decreasing_by
  all_goals simp only [next_current]; assumption

theorem clock_policy_forces (m : BoardMoves Position) (c : Table Position)
    (valid : Valid (boardArena m) c) (lead : Position → Nat)
    (plan : ClockPlan m c lead) (s : State Position) (g : Goal)
    (ok : QuietFresh c.rank lead s) (hs : c.label s.current = g.value) :
    Forces (fullArena m) g (some s) :=
  clock_policy_forces_of_terminals m c (fun p v _ h => valid.terminal p v h)
    lead plan s g ok hs

theorem clock_fresh_decisive (m : BoardMoves Position) (c : Table Position)
    (valid : Valid (boardArena m) c) (lead : Position → Nat)
    (plan : ClockPlan m c lead) (p : Position) (g : Goal) :
    c.label p = g.value ↔ Forces (fullArena m) g (some (initial p)) := by
  constructor
  · intro h
    have hne : c.label p ≠ .draw := by rw [h]; cases g <;> decide
    exact clock_policy_forces m c valid lead plan (initial p) g
      (quietInitial c.rank lead p (plan.safe p hne)) h
  · intro hf
    obtain ⟨s, eq, hboard⟩ := history_forces_board m hf
    cases eq
    exact forces_agree valid hboard

#print axioms clock_fresh_decisive
end ClassicGames.History
