import Retrograde

namespace ClassicGames.History

open ClassicGames.Retrograde

/-- A position includes the player to move. `prior` excludes the current
position, which is included when testing a proposed repetition. -/
structure State (Position : Type) where
  current : Position
  prior : List Position
  quiet : Nat
  deriving DecidableEq

variable {Position : Type}

def quietLimit : Nat := 80

def initial (p : Position) : State Position := ⟨p, [], 0⟩

def next (s : State Position) (p : Position) (progress : Bool) : State Position :=
  if progress then ⟨p, [], 0⟩
  else ⟨p, s.current :: s.prior, min quietLimit (s.quiet + 1)⟩

/-- Literal WCDF 1.32.1: a contemplated legal successor would occur for
the third time precisely when it has occurred twice already. Claiming is
optional; a fourth occurrence is not treated as a fresh third occurrence. -/
def repetition [DecidableEq Position] (s : State Position) (p : Position) : Prop :=
  ((s.current :: s.prior).filter (· = p)).length = 2

def claim [DecidableEq Position] (moves : Position → List Position) (s : State Position) : Prop :=
  quietLimit ≤ s.quiet ∨ ∃ p, p ∈ moves s.current ∧ repetition s p

/-- Uncompressed clock for a newest-first log: `true` is irreversible
progress (captured a piece or advanced an uncrowned man). -/
def rawQuiet : List Bool → Nat
  | false :: rest => rawQuiet rest + 1
  | _ => 0

def clippedQuiet (log : List Bool) : Nat := min quietLimit (rawQuiet log)

theorem clippedQuiet_claim (log : List Bool) :
    quietLimit ≤ clippedQuiet log ↔ quietLimit ≤ rawQuiet log := by
  unfold clippedQuiet
  omega

theorem clippedQuiet_next (progress : Bool) (log : List Bool) :
    clippedQuiet (progress :: log) =
      if progress then 0 else min quietLimit (clippedQuiet log + 1) := by
  cases progress with
  | true => simp [clippedQuiet, rawQuiet]
  | false =>
      simp only [clippedQuiet, rawQuiet, Bool.false_eq_true, ↓reduceIte]
      omega

theorem saturated_next (s : State Position) (p : Position)
    (hq : quietLimit ≤ s.quiet) :
    (next s p false).quiet = quietLimit := by
  simp [next]
  omega

/-- A progress phase is measured by a natural potential that strictly
decreases on progress. Within a phase the number of still-unspent quiet
plies decreases. The cap edge needs a separate game-equivalence argument. -/
def phaseRank (potential : Position → Nat) (s : State Position) : Nat :=
  (quietLimit + 1) * potential s.current + (quietLimit - s.quiet)

theorem rank_progress (potential : Position → Nat) (s : State Position) (p : Position)
    (hp : potential p < potential s.current) :
    phaseRank potential (next s p true) < phaseRank potential s := by
  simp [phaseRank, next, quietLimit] at *
  omega

theorem rank_quiet (potential : Position → Nat) (s : State Position) (p : Position)
    (hp : potential p ≤ potential s.current) (hq : s.quiet < quietLimit) :
    phaseRank potential (next s p false) < phaseRank potential s := by
  simp [phaseRank, next, quietLimit] at *
  omega

theorem filter_empty_of_potential_lt [DecidableEq Position] (potential : Position → Nat)
    (old : List Position) (p : Position)
    (separated : ∀ t, t ∈ old → potential p < potential t) :
    old.filter (· = p) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro t hm
  have hp := separated t hm
  have hne : t ≠ p := by
    intro he
    subst t
    omega
  simp [hne]

/-- History entries with strictly greater potential can never match a
future target in the current or a lower phase. Consequently they cannot
supply a proposed third occurrence. -/
theorem repeat_count_drop_old [DecidableEq Position] (potential : Position → Nat)
    (live dead : List Position) (p : Position)
    (separated : ∀ t, t ∈ dead → potential p < potential t) :
    ((live ++ dead).filter (· = p)).length =
      (live.filter (· = p)).length := by
  rw [List.filter_append, filter_empty_of_potential_lt potential dead p separated]
  simp

theorem no_win_of_terminal_draw {g : Arena Position} {s : Position}
    (h : g.terminal s = some .draw) : ¬ Forces g .win s := by
  intro hf
  cases hf with
  | terminal ht => simp [h, Goal.value] at ht
  | winStep hnt _ _ => simp [h] at hnt

theorem no_loss_of_draw_claim {g : Arena Position} {s d : Position}
    (hs : g.terminal s = none) (hm : d ∈ g.moves s)
    (hd : g.terminal d = some .draw) : ¬ Forces g .loss s := by
  intro hf
  cases hf with
  | terminal ht => simp [hs] at ht
  | lossStep _ f => exact no_win_of_terminal_draw hd (f d hm)

/-- Delete a move only when both endpoints have a retained immediate
draw option. Such a move cannot witness a win (its destination is not
losing), and the source would not be a loss with or without that move.
This proves preservation in both directions, without appealing to a
bounded game length or assuming that players must make draw claims. -/
theorem prune_claim_moves [DecidableEq Position] {g k : Arena Position}
    (sameTerminal : ∀ s, g.terminal s = k.terminal s)
    (kept : ∀ s t, t ∈ k.moves s → t ∈ g.moves s)
    (deletedClaims : ∀ s t, t ∈ g.moves s → t ∉ k.moves s →
      ∃ a b, a ∈ k.moves s ∧ b ∈ k.moves t ∧
        g.terminal a = some .draw ∧ g.terminal b = some .draw)
    (nonterminalTargets : ∀ s t, t ∈ g.moves s → t ∉ k.moves s →
      g.terminal t = none)
    (goal : Goal) (s : Position) :
    Forces g goal s ↔ Forces k goal s := by
  constructor
  · intro hf
    induction hf with
    | terminal ht => exact Forces.terminal ((sameTerminal _).symm.trans ht)
    | @winStep s t ht hm f ih =>
        by_cases hk : t ∈ k.moves s
        · exact Forces.winStep ((sameTerminal _).symm.trans ht) hk ih
        · obtain ⟨_, b, _, hb, _, hd⟩ := deletedClaims s t hm hk
          exact False.elim (no_loss_of_draw_claim
            (nonterminalTargets s t hm hk) (kept t b hb) hd f)
    | @lossStep s ht _ ih =>
        exact Forces.lossStep ((sameTerminal _).symm.trans ht)
          (fun t hm => ih t (kept s t hm))
  · intro hf
    induction hf with
    | terminal ht => exact Forces.terminal ((sameTerminal _).trans ht)
    | @winStep s t ht hm _ ih =>
        exact Forces.winStep ((sameTerminal _).trans ht) (kept s t hm) ih
    | @lossStep s ht f ih =>
        apply Forces.lossStep ((sameTerminal _).trans ht)
        intro t hm
        by_cases hk : t ∈ k.moves s
        · exact ih t hk
        · obtain ⟨a, _, ha, _, hd, _⟩ := deletedClaims s t hm hk
          exact False.elim (no_win_of_terminal_draw ((sameTerminal _).symm.trans hd) (f a ha))

end ClassicGames.History

#print axioms ClassicGames.History.prune_claim_moves
#print axioms ClassicGames.History.rank_progress


namespace ClassicGames.History

open ClassicGames.Retrograde

variable {Position : Type} [DecidableEq Position]

/-- Input moves are whole turns, not individual jumps. The flag is true
if a piece was removed or the moving piece was an uncrowned man. -/
abbrev BoardMoves (Position : Type) := Position → List (Position × Bool)

/-- The `none` node is a draw claim, distinct from a blocked board. -/
abbrev Node (Position : Type) := Option (State Position)

def available (m : BoardMoves Position) (s : State Position) : Prop :=
  claim (fun p => (m p).map Prod.fst) s

instance (m : BoardMoves Position) (s : State Position) : Decidable (available m s) := by
  unfold available claim repetition
  infer_instance

def boardTerminal (m : BoardMoves Position) : Node Position → Option Value
  | none => some .draw
  | some s => if (m s.current).isEmpty then some .loss else none

def fullMoves (m : BoardMoves Position) : Node Position → List (Node Position)
  | none => []
  | some s =>
    if (m s.current).isEmpty then []
    else
      let children := (m s.current).map fun (p, b) => some (next s p b)
      if available m s then none :: children else children

/-- Keep all terminal successors, but omit moves between two
nonterminal claimable capped-clock states. -/
def keepMove (m : BoardMoves Position) : Node Position → Node Position → Bool
  | some s, some t =>
      decide (s.quiet < quietLimit ∨ t.quiet < quietLimit) ||
      (m t.current).isEmpty
  | _, _ => true

def prunedMoves (m : BoardMoves Position) (s : Node Position) : List (Node Position) :=
  (fullMoves m s).filter (keepMove m s)

theorem claim_edge (m : BoardMoves Position) {s : State Position}
    (hq : quietLimit ≤ s.quiet) (hnt : boardTerminal m (some s) = none) :
    none ∈ prunedMoves m (some s) := by
  have hn : (m s.current).isEmpty = false := by
    cases he : (m s.current).isEmpty
    · rfl
    · simp [boardTerminal, he] at hnt
  have hc : available m s := Or.inl hq
  simp [prunedMoves, keepMove, fullMoves, hn, hc]

omit [DecidableEq Position] in
theorem keep_from_uncapped (m : BoardMoves Position) {s : State Position}
    (hs : s.quiet < quietLimit) (t : Node Position) : keepMove m (some s) t = true := by
  cases t <;> simp [keepMove, hs]

def prunedArena (m : BoardMoves Position) : Arena (Node Position) where
  moves := prunedMoves m
  terminal := boardTerminal m
  nonempty := by
    intro ss hs
    cases ss with
    | none => simp [boardTerminal] at hs
    | some s =>
      by_cases hq : quietLimit ≤ s.quiet
      · exact ⟨none, claim_edge m hq hs⟩
      · have under : s.quiet < quietLimit := by omega
        cases hm : m s.current with
        | nil => simp [boardTerminal, hm] at hs
        | cons head tail =>
          refine ⟨some (next s head.1 head.2), ?_⟩
          rw [prunedMoves, List.mem_filter]
          refine ⟨?_, keep_from_uncapped m under _⟩
          by_cases hc : available m s
          · simp [fullMoves, hm, hc]
          · simp [fullMoves, hm, hc]

def fullArena (m : BoardMoves Position) : Arena (Node Position) where
  moves := fullMoves m
  terminal := boardTerminal m
  nonempty := by
    intro s hs
    obtain ⟨t, ht⟩ := (prunedArena m).nonempty s hs
    exact ⟨t, (List.mem_filter.mp ht).1⟩

theorem deleted_move_data (m : BoardMoves Position) {s t : Node Position}
    (hm : t ∈ fullMoves m s) (hk : t ∉ prunedMoves m s) :
    ∃ x y, s = some x ∧ t = some y ∧
      quietLimit ≤ x.quiet ∧ quietLimit ≤ y.quiet ∧
      boardTerminal m s = none ∧ boardTerminal m t = none := by
  have hfalse : keepMove m s t = false := by
    cases htest : keepMove m s t
    · rfl
    · exact False.elim (hk (List.mem_filter.mpr ⟨hm, htest⟩))
  cases s with
  | none => simp [fullMoves] at hm
  | some s =>
    cases t with
    | none => simp [keepMove] at hfalse
    | some t =>
      simp only [keepMove, Bool.or_eq_false_iff, decide_eq_false_iff_not,
        not_or] at hfalse
      have hn : (m s.current).isEmpty = false := by
        cases he : (m s.current).isEmpty
        · rfl
        · simp [fullMoves, he] at hm
      exact ⟨s, t, rfl, rfl, by omega, by omega,
        by simp [boardTerminal, hn], by simp [boardTerminal, hfalse.2]⟩

/-- Concretely apply the claim-preserving theorem to the 80-ply cap.
Mating/blocking moves at the cap remain, as do all irreversible moves. -/
theorem cap_pruning (m : BoardMoves Position) (goal : Goal) (s : Node Position) :
    Forces (fullArena m) goal s ↔ Forces (prunedArena m) goal s := by
  apply prune_claim_moves
  · intro t
    rfl
  · intro t u hm
    exact (List.mem_filter.mp hm).1
  · intro t u hm hk
    obtain ⟨x,y,rfl,rfl,hx,hy,ht,hu⟩ := deleted_move_data m hm hk
    exact ⟨none, none, claim_edge m hx ht, claim_edge m hy hu, rfl, rfl⟩
  · intro t u hm hk
    obtain ⟨_,_,_,_,_,_,_,hu⟩ := deleted_move_data m hm hk
    exact hu

end ClassicGames.History

#print axioms ClassicGames.History.cap_pruning


namespace ClassicGames.History

open ClassicGames.Retrograde

variable {Position : Type} [DecidableEq Position]

theorem full_edge_nonterminal (m : BoardMoves Position) {s t : Node Position}
    (h : t ∈ fullMoves m s) : boardTerminal m s = none := by
  cases s with
  | none => simp [fullMoves] at h
  | some s =>
    cases he : (m s.current).isEmpty
    · simp [boardTerminal, he]
    · simp [fullMoves, he] at h

theorem full_some_edge (m : BoardMoves Position) {s t : State Position}
    (h : some t ∈ fullMoves m (some s)) :
    ∃ pb, pb ∈ m s.current ∧ next s pb.1 pb.2 = t := by
  cases he : (m s.current).isEmpty
  · by_cases hc : available m s
    · simpa [fullMoves, he, hc, List.mem_map] using h
    · simpa [fullMoves, he, hc, List.mem_map] using h
  · simp [fullMoves, he] at h

def nodeRank (m : BoardMoves Position) (potential : Position → Nat)
    (s : Node Position) : Nat :=
  match s with
  | none => 0
  | some s =>
    if (m s.current).isEmpty then 0 else 1 + phaseRank potential s

theorem pruned_rank (m : BoardMoves Position) (potential : Position → Nat)
    (progress : ∀ s pb, pb ∈ m s → pb.2 = true → potential pb.1 < potential s)
    (quiet : ∀ s pb, pb ∈ m s → pb.2 = false → potential pb.1 ≤ potential s)
    {s t : Node Position} (hm : t ∈ prunedMoves m s) :
    nodeRank m potential t < nodeRank m potential s := by
  obtain ⟨edge, kept⟩ := List.mem_filter.mp hm
  have active := full_edge_nonterminal m edge
  cases s with
  | none => simp [boardTerminal] at active
  | some s =>
    have hns : (m s.current).isEmpty = false := by
      cases he : (m s.current).isEmpty
      · rfl
      · simp [boardTerminal, he] at active
    cases t with
    | none => simp [nodeRank, hns]; omega
    | some t =>
      cases hnt : (m t.current).isEmpty
      · obtain ⟨⟨p,b⟩, he, ht⟩ := full_some_edge m edge
        have hs : s.quiet < quietLimit ∨ t.quiet < quietLimit := by
          simpa [keepMove, hnt] using kept
        simp only [nodeRank, hns, hnt, Bool.false_eq_true, ↓reduceIte]
        subst t
        have descent : phaseRank potential (next s p b) < phaseRank potential s := by
          cases hflag : b with
          | true => exact rank_progress potential s p (progress s.current (p,b) he hflag)
          | false =>
              have hq : s.quiet < quietLimit := by
                rcases hs with hs | ht
                · exact hs
                · by_cases hc : s.quiet < quietLimit
                  · exact hc
                  · change (next s p b).quiet < quietLimit at ht
                    rw [hflag, saturated_next s p (by omega)] at ht
                    exact False.elim ((Nat.lt_irrefl quietLimit) ht)
              exact rank_quiet potential s p (quiet s.current (p,b) he hflag) hq
        exact Nat.add_lt_add_left descent 1
      · simp [nodeRank, hns, hnt]; omega

end ClassicGames.History

#print axioms ClassicGames.History.pruned_rank

