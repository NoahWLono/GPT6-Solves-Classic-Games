import ClockTransfer

namespace ClassicGames.History

open ClassicGames.Retrograde
variable {Position : Type} [DecidableEq Position]

/-- Old positions at or above the current strategy rank can never reappear
on a strictly descending play. Repeats there do not spoil the proof. -/
structure LiveQuiet (rank lead : Position → Nat) (s : State Position) : Prop where
  noDoubleBelow : ∀ p, rank p < rank s.current →
    (s.prior.filter (· = p)).length < 2
  slack : s.quiet + lead s.current < quietLimit

def liveGuard (rank lead : Position → Nat) (s : State Position) : Bool :=
  decide (s.quiet+lead s.current < quietLimit) &&
    s.prior.all (fun p =>
      decide (rank p < rank s.current →
        (s.prior.filter (· = p)).length < 2))

theorem liveGuard_sound (rank lead : Position → Nat) (s : State Position)
    (ok : liveGuard rank lead s = true) : LiveQuiet rank lead s := by
  simp only [liveGuard,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  constructor
  · intro p hp
    by_cases h : p ∈ s.prior
    · exact ok.2 p h hp
    · have empty : (s.prior.filter (· = p)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro q hq
        have hn : q ≠ p := fun eq => h (eq ▸ hq)
        simp [hn]
      simp [empty]
  · exact ok.1

theorem liveQuietNext {rank lead : Position → Nat} {s : State Position}
    (ok : LiveQuiet rank lead s) (p : Position) (b : Bool)
    (down : rank p < rank s.current) (safe : lead p < quietLimit)
    (budget : b = true ∨ lead p + 1 ≤ lead s.current) :
    LiveQuiet rank lead (next s p b) := by
  cases b with
  | true => exact ⟨by simp [next], by simpa [next] using safe⟩
  | false =>
    constructor
    · intro t ht
      change rank t < rank p at ht
      have diff : s.current ≠ t := by
        intro eq
        rw [←eq] at ht
        omega
      simpa [next,diff] using ok.noDoubleBelow t (Nat.lt_trans ht down)
    · change min quietLimit (s.quiet+1) + lead p < quietLimit
      have h := ok.slack
      have k : lead p + 1 ≤ lead s.current := by simpa using budget
      omega

theorem noClaimLive (m : BoardMoves Position) {rank lead : Position → Nat}
    {s : State Position} (ok : LiveQuiet rank lead s)
    (down : ∀ pb, pb ∈ m s.current → rank pb.1 < rank s.current) : ¬ available m s := by
  intro h
  cases h with
  | inl h => have h' := ok.slack; omega
  | inr h =>
    obtain ⟨p,hm,hr⟩ := h
    obtain ⟨pb,hpb,rfl⟩ := List.mem_map.mp hm
    have hd := down pb hpb
    have hn := ok.noDoubleBelow pb.1 hd
    have diff : s.current ≠ pb.1 := by
      intro eq
      rw [eq] at hd
      exact Nat.lt_irrefl _ hd
    simp [repetition,diff] at hr
    omega

theorem clock_policy_forces_live (m : BoardMoves Position) (c : Table Position)
    (terminalAgrees : ∀ p v, c.label p ≠ .draw →
      (boardArena m).terminal p = some v → c.label p = v) (lead : Position → Nat)
    (plan : ClockPlan m c lead) (s : State Position) (g : Goal)
    (ok : LiveQuiet c.rank lead s) (hs : c.label s.current = g.value) :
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
        (clock_policy_forces_live m c terminalAgrees lead plan (next s pb.1 pb.2) .loss
          (liveQuietNext ok _ _ hd hsafe hb)
          (by simp [hl]; rfl))
    | loss =>
      apply Forces.lossStep hnt
      intro t hm
      cases t with
      | none =>
        have hnc := noClaimLive m ok (fun pb hp => (plan.lossStep s.current ht hs pb hp).2.1)
        by_cases hempty : (m s.current).isEmpty = true
        · simp [fullArena, fullMoves, hempty] at hm
        · have hb : (m s.current).isEmpty = false := by
            cases hh : (m s.current).isEmpty <;> simp_all
          simp [fullArena, fullMoves, hb, hnc, List.mem_map] at hm
      | some y =>
        obtain ⟨pb, hp, rfl⟩ := full_some_edge m hm
        obtain ⟨hl, hd, hb⟩ := plan.lossStep s.current ht hs pb hp
        have hsafe := plan.safe pb.1 (by simp [hl])
        exact clock_policy_forces_live m c terminalAgrees lead plan (next s pb.1 pb.2) .win
          (liveQuietNext ok _ _ hd hsafe hb) (by simp [hl]; rfl)
termination_by c.rank s.current
decreasing_by
  all_goals simp only [next_current]; assumption

#print axioms clock_policy_forces_live
end ClassicGames.History
