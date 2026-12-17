import WireClock

namespace ClassicGames.History

open Retrograde

variable {S : Type} [DecidableEq S]

def cutMoves (m : BoardMoves S) (domain : S → Prop)
    (closed : ∀ s pb, domain s → pb ∈ m s → domain pb.1) :
    BoardMoves {s // domain s} := fun s =>
  (m s.val).attach.map fun p => (⟨p.val.1,closed s.val p.val s.property p.property⟩,p.val.2)

def cutTable (c : Table S) (domain : S → Prop) : Table {s // domain s} :=
  ⟨fun s => c.label s.val,fun s => c.rank s.val⟩

def cutLead (lead : S → Nat) (domain : S → Prop) : {s // domain s} → Nat :=
  fun s => lead s.val

theorem cutMoves_project (m : BoardMoves S) (domain : S → Prop) (closed)
    (s : {s // domain s}) :
    (cutMoves m domain closed s).map (fun p => (p.1.val,p.2)) = m s.val := by
  simp only [cutMoves,List.map_map]
  change (m s.val).attach.map Subtype.val = _
  exact List.attach_map_subtype_val _

theorem cutTerminal (m : BoardMoves S) (domain : S → Prop) (closed)
    (s : {s // domain s}) :
    (boardArena (cutMoves m domain closed)).terminal s = (boardArena m).terminal s.val := by
  change (if (cutMoves m domain closed s).isEmpty then some Value.loss else none) =
    (if (m s.val).isEmpty then some Value.loss else none)
  rw [← cutMoves_project m domain closed s]
  cases cutMoves m domain closed s <;> rfl

theorem clockAt_cut (m : BoardMoves S) (c : Table S) (lead : S → Nat)
    (domain : S → Prop) (closed) (s : {s // domain s}) :
    clockAt (cutMoves m domain closed) (boardArena (cutMoves m domain closed)).terminal
      (cutTable c domain) (cutLead lead domain) s =
    clockAt m (boardArena m).terminal c lead s.val := by
  rw [clockAt,clockAt,cutTerminal]
  have eq : m s.val = (cutMoves m domain closed s).map (fun p => (p.1.val,p.2)) :=
    (cutMoves_project m domain closed s).symm
  simp [cutTable,cutLead,clockEdge,eq,List.any_map,List.all_map,Function.comp_def]

theorem clock_plan_on_verified_slice (m : BoardMoves S) (c : Table S) (lead : S → Nat)
    (domain : S → Prop)
    (closed : ∀ s pb, domain s → pb ∈ m s → domain pb.1)
    (checked : ∀ s, domain s → clockAt m (boardArena m).terminal c lead s = true) :
    ClockPlan (cutMoves m domain closed) (cutTable c domain) (cutLead lead domain) :=
  clock_plan_of_check _ _ _ (fun s => by
    rw [clockAt_cut]
    exact checked s.val s.property)

#print axioms clock_plan_on_verified_slice
end ClassicGames.History

namespace ClassicGames.Checkers.Wire

open Retrograde History

theorem wire_terminal_has_value (p : Position) :
    (terminal p).isSome = ((boardArena liveMoves).terminal p).isSome := by
  cases ho : has p.board p.turn <;> cases he : has p.board p.turn.other <;>
    simp [terminal, boardArena, liveMoves, children, historyMoves,ho,he]

/-- The synthetic one-sided row convention can change a terminal *label*,
    but not whether a terminal needs a quiet continuation. -/
theorem clock_wire_matches_board_check (c : Table Position) (lead : Position → Nat) (p : Position) :
    clockAt liveMoves terminal c lead p =
      clockAt liveMoves (boardArena liveMoves).terminal c lead p := by
  simp [clockAt, wire_terminal_has_value]

theorem wire_clock_plan_of_slice (rows : Rows) (domain : Position → Prop)
    (closed : ∀ p move, domain p → move ∈ liveMoves p → domain move.1)
    (checked : ∀ p, domain p → clockAt liveMoves terminal (table rows) (leadOf rows) p = true) :
    ClockPlan (cutMoves liveMoves domain closed)
      (cutTable (table rows) domain) (cutLead (leadOf rows) domain) := by
  apply clock_plan_on_verified_slice
  intro p hp
  rw [← clock_wire_matches_board_check]
  exact checked p hp

#print axioms wire_clock_plan_of_slice
end ClassicGames.Checkers.Wire
