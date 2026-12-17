import History

namespace ClassicGames.History

/-- `(p, b)` records an earlier position and whether the turn leaving
that position was irreversible, newest entry first. -/
structure Trace (Position : Type) where
  current : Position
  log : List (Position × Bool)

namespace Trace

variable {Position : Type}

def push (h : Trace Position) (p : Position) (progress : Bool) : Trace Position :=
  ⟨p, (h.current, progress) :: h.log⟩

def live (log : List (Position × Bool)) : List (Position × Bool) :=
  log.takeWhile (fun t => !t.2)

def dead (log : List (Position × Bool)) : List (Position × Bool) :=
  log.dropWhile (fun t => !t.2)

def compress (h : Trace Position) : State Position :=
  ⟨h.current, (live h.log).map Prod.fst, clippedQuiet (h.log.map Prod.snd)⟩

theorem compress_push (h : Trace Position) (p : Position) (b : Bool) :
    (h.push p b).compress = next h.compress p b := by
  cases b <;> simp [compress, push, live, next, clippedQuiet_next]

/-- Abstract legal trace invariant: potential strictly drops on progress,
and never increases otherwise. The links need not be recomputed to count
occurrences once this invariant is established. -/
inductive Potentials (potential : Position → Nat) :
    Position → List (Position × Bool) → Prop where
  | nil {a} : Potentials potential a []
  | cons {a p progress log} :
     (if progress then potential a < potential p else potential a ≤ potential p) →
     Potentials potential p log → Potentials potential a ((p,progress) :: log)

theorem Potentials.allOlder {potential : Position → Nat}
    {p : Position} {log : List (Position × Bool)} (ok : Potentials potential p log)
    (t : Position × Bool) (ht : t ∈ log) : potential p ≤ potential t.1 := by
  induction ok with
  | nil => simp at ht
  | @cons a p progress log step _ ih =>
    have le : potential a ≤ potential p := by
      cases progress <;> simp at step <;> omega
    rw [List.mem_cons] at ht
    rcases ht with ht | ht
    · subst t
      exact le
    · exact Nat.le_trans le (ih ht)

theorem Potentials.deadOlder {potential : Position → Nat}
    {p : Position} {log : List (Position × Bool)} (ok : Potentials potential p log)
    (t : Position × Bool) (ht : t ∈ dead log) : potential p < potential t.1 := by
  induction ok with
  | nil => simp [dead] at ht
  | @cons a p progress log step earlier ih =>
    cases progress with
    | false =>
      simp [dead] at ht
      simp at step
      -- The head was quiet; the first discarded entry is in the older tail.
      exact Nat.lt_of_le_of_lt step (ih ht)
    | true =>
      simp [dead] at ht
      simp at step
      -- The head is the first progress turn. Its source and every
      -- earlier position were in a strictly higher phase.
      rcases ht with ht | ht
      · subst t
        exact step
      · exact Nat.lt_of_lt_of_le step (earlier.allOlder t ht)

/-- Counting a proposed successor in the compressed segment gives the
same result as counting it in the entire play log. The successor must be
a nonincreasing-potential move. -/
theorem count_compress [DecidableEq Position] (potential : Position → Nat)
    (h : Trace Position) (ok : Potentials potential h.current h.log)
    (p : Position) (hp : potential p ≤ potential h.current) :
    ((h.compress.current :: h.compress.prior).filter (· = p)).length =
      ((h.current :: h.log.map Prod.fst).filter (· = p)).length := by
  have hsplit : live h.log ++ dead h.log = h.log :=
    List.takeWhile_append_dropWhile
  unfold compress
  dsimp
  have hsep : ∀ t, t ∈ (dead h.log).map Prod.fst → potential p < potential t := by
    intro t ht
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
    exact Nat.lt_of_le_of_lt hp (ok.deadOlder q hq)
  have he := repeat_count_drop_old potential
    (h.current :: (live h.log).map Prod.fst) ((dead h.log).map Prod.fst) p hsep
  rw [List.cons_append, ← List.map_append, hsplit] at he
  exact he.symm

/-- Claim computation on a compressed trace agrees with the original
exact-third and 80-quiet-ply checks conducted on the complete log. -/
theorem claim_compress [DecidableEq Position] (m : BoardMoves Position)
    (potential : Position → Nat) (h : Trace Position)
    (ok : Potentials potential h.current h.log)
    (nonIncreasing : ∀ pb, pb ∈ m h.current → potential pb.1 ≤ potential h.current) :
    available m h.compress ↔
      quietLimit ≤ rawQuiet (h.log.map Prod.snd) ∨
      ∃ pb, pb ∈ m h.current ∧
       ((h.current :: h.log.map Prod.fst).filter (· = pb.1)).length = 2 := by
  unfold available claim repetition
  change quietLimit ≤ clippedQuiet (h.log.map Prod.snd) ∨ _ ↔ _
  rw [clippedQuiet_claim]
  apply or_congr Iff.rfl
  simp only [compress, List.mem_map]
  constructor
  · rintro ⟨p, ⟨pb, hm, rfl⟩, he⟩
    exact ⟨pb, hm, (count_compress potential h ok pb.1 (nonIncreasing pb hm)).symm.trans he⟩
  · rintro ⟨pb, hm, he⟩
    exact ⟨pb.1, ⟨pb, hm, rfl⟩, (count_compress potential h ok pb.1 (nonIncreasing pb hm)).trans he⟩

end Trace
end ClassicGames.History

#print axioms ClassicGames.History.Trace.claim_compress

