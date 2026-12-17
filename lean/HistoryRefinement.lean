import History

namespace ClassicGames.History

open ClassicGames.Retrograde

variable {Position : Type} [DecidableEq Position]

/-- The same board moves, without any history-dependent draw claims. -/
def boardArena (m : BoardMoves Position) : Arena Position where
  moves p := (m p).map Prod.fst
  terminal p := if (m p).isEmpty then some .loss else none
  nonempty := by
    intro p h
    cases hm : m p with
    | nil => simp [hm] at h
    | cons head tail => exact ⟨head.1, by simp [hm]⟩

theorem lift_board_edge (m : BoardMoves Position) (s : State Position) (pb : Position × Bool)
    (hm : pb ∈ m s.current) : some (next s pb.1 pb.2) ∈ fullMoves m (some s) := by
  have hn : (m s.current).isEmpty = false := by
    cases h : m s.current <;> simp_all
  have hl : some (next s pb.1 pb.2) ∈
      (m s.current).map (fun r => some (next s r.1 r.2)) :=
    List.mem_map.mpr ⟨pb, hm, rfl⟩
  by_cases hc : available m s
  · simp [fullMoves, hn, hc, hl]
  · simp [fullMoves, hn, hc, hl]

/-- An optional claim is a draw rather than a win. Adding those options
to play cannot make a player able to force a decisive outcome unavailable
in the board-only game. This is a proof about every trace state, not a
heuristic or just a statement about a fresh board. -/
theorem history_forces_board (m : BoardMoves Position) {g : Goal} {s : Node Position}
    (f : Forces (fullArena m) g s) :
    ∃ t : State Position, s = some t ∧ Forces (boardArena m) g t.current := by
  induction f with
  | @terminal g s h =>
    cases s with
    | none => cases g <;> simp [fullArena, boardTerminal, Goal.value] at h
    | some t => exact ⟨t, rfl, Forces.terminal h⟩
  | @winStep s t hnt e _ ih =>
    obtain ⟨u, rfl, fu⟩ := ih
    cases s with
    | none => simp [fullArena, boardTerminal] at hnt
    | some x =>
      obtain ⟨pb, hp, he⟩ := full_some_edge m e
      have he' : pb.1 = u.current := by
        rw [← he]
        cases pb.2 <;> rfl
      refine ⟨x, rfl, Forces.winStep hnt ?_ fu⟩
      exact List.mem_map.mpr ⟨pb, hp, he'⟩
  | @lossStep s hnt _ ih =>
    cases s with
    | none => simp [fullArena, boardTerminal] at hnt
    | some x =>
      refine ⟨x, rfl, Forces.lossStep hnt ?_⟩
      intro p hp
      obtain ⟨pb, hm, rfl⟩ := List.mem_map.mp hp
      obtain ⟨u, he, fu⟩ := ih _ (lift_board_edge m x pb hm)
      have hcur : pb.1 = u.current := calc
        pb.1 = (next x pb.1 pb.2).current := by cases pb.2 <;> rfl
        _ = u.current := congrArg State.current (Option.some.inj he)
      rw [hcur]
      exact fu

theorem history_draw_of_board_draw (m : BoardMoves Position) (s : State Position)
    (notWin : ¬ Forces (boardArena m) .win s.current)
    (notLoss : ¬ Forces (boardArena m) .loss s.current) :
    ¬ Forces (fullArena m) .win (some s) ∧ ¬ Forces (fullArena m) .loss (some s) := by
  constructor
  · intro h
    obtain ⟨_, he, hb⟩ := history_forces_board m h
    cases he
    apply notWin hb
  · intro h
    obtain ⟨_, he, hb⟩ := history_forces_board m h
    cases he
    apply notLoss hb

end ClassicGames.History

#print axioms ClassicGames.History.history_draw_of_board_draw

