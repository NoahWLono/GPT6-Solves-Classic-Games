import Trace

namespace ClassicGames.Retrograde

/-- A projection preserving terminal observations and the complete list
of legal actions preserves and reflects each finite forced-outcome proof. -/
theorem forces_of_projection {A B : Type} (g : Arena A) (k : Arena B) (map : A → B)
    (terminal : ∀ s, g.terminal s = k.terminal (map s))
    (moves : ∀ s, (g.moves s).map map = k.moves (map s))
    (goal : Goal) (s : A) : Forces g goal s ↔ Forces k goal (map s) := by
  have send {s t : A} (hm : t ∈ g.moves s) : map t ∈ k.moves (map s) := by
    rw [← moves]
    exact List.mem_map.mpr ⟨t, hm, rfl⟩
  have lift {s : A} {b : B} (hm : b ∈ k.moves (map s)) :
      ∃ t, t ∈ g.moves s ∧ map t = b := by
    rw [← moves] at hm
    exact List.mem_map.mp hm
  have backward {goal : Goal} {b : B} (f : Forces k goal b) :
      ∀ a : A, map a = b → Forces g goal a := by
    induction f with
    | terminal ht =>
      intro a h
      exact Forces.terminal ((terminal a).trans (by simpa only [h] using ht))
    | @winStep b t ht hm _ ih =>
      intro a h
      have hm' : t ∈ k.moves (map a) := by rwa [h]
      obtain ⟨u, hu, eq⟩ := lift hm'
      exact Forces.winStep ((terminal a).trans (by simpa only [h] using ht)) hu (ih u eq)
    | @lossStep b ht _ ih =>
      intro a h
      refine Forces.lossStep ((terminal a).trans (by simpa only [h] using ht)) ?_
      intro u hu
      have mem := send hu
      rw [h] at mem
      exact ih (map u) mem u rfl
  refine ⟨?_, fun h => backward h s rfl⟩
  intro f
  induction f with
  | terminal ht => exact Forces.terminal ((terminal _).symm.trans ht)
  | winStep ht hm _ ih => exact Forces.winStep ((terminal _).symm.trans ht) (send hm) ih
  | lossStep ht _ ih =>
    refine Forces.lossStep ((terminal _).symm.trans ht) ?_
    intro b hb
    obtain ⟨u, hu, rfl⟩ := lift hb
    exact ih u hu

end ClassicGames.Retrograde

namespace ClassicGames.History.Trace

open ClassicGames.Retrograde

variable {Position : Type} [DecidableEq Position]

/-- The complete turn log contains only legal turns. Empty traces may
start from any supplied board; the theorem does not require that board
to be the tournament opening. -/
inductive Legal (m : BoardMoves Position) : Trace Position → Prop where
  | init (p : Position) : Legal m ⟨p, []⟩
  | advance {h : Trace Position} {pb : Position × Bool} :
    Legal m h → pb ∈ m h.current → Legal m (h.push pb.1 pb.2)

omit [DecidableEq Position] in
theorem Legal.potentials (m : BoardMoves Position) (potential : Position → Nat)
    (decreases : ∀ p pb, pb ∈ m p →
      if pb.2 then potential pb.1 < potential p else potential pb.1 ≤ potential p)
    {h : Trace Position} (ok : Legal m h) : Potentials potential h.current h.log := by
  induction ok with
  | init => exact Potentials.nil
  | advance _ hm ih => exact Potentials.cons (decreases _ _ hm) ih

abbrev FullNode (m : BoardMoves Position) := Option {h : Trace Position // Legal m h}

def rawClaim (m : BoardMoves Position) (h : Trace Position) : Prop :=
  quietLimit ≤ rawQuiet (h.log.map Prod.snd) ∨
    ∃ pb, pb ∈ m h.current ∧ ((h.current :: h.log.map Prod.fst).filter (· = pb.1)).length = 2

instance (m : BoardMoves Position) (h : Trace Position) : Decidable (rawClaim m h) := by
  unfold rawClaim
  infer_instance

def project (m : BoardMoves Position) (a : FullNode m) : Node Position :=
  a.map fun h => h.val.compress

def rawTerminal (m : BoardMoves Position) (a : FullNode m) : Option Value :=
  boardTerminal m (project m a)

def rawMoves (m : BoardMoves Position) : FullNode m → List (FullNode m)
  | none => []
  | some h =>
    if (m h.val.current).isEmpty then []
    else
      let children := (m h.val.current).attach.map
        (fun pb => some ⟨h.val.push pb.val.1 pb.val.2, Legal.advance h.property pb.property⟩)
      if rawClaim m h.val then none :: children else children

def traceArena (m : BoardMoves Position) : Arena (FullNode m) where
  terminal := rawTerminal m
  moves := rawMoves m
  nonempty := by
    intro s hs
    cases s with
    | none => simp [rawTerminal, project, boardTerminal] at hs
    | some h =>
      cases he : m h.val.current with
      | nil => simp [rawTerminal, project, boardTerminal, compress, he] at hs
      | cons u rest =>
        have hm : u ∈ m h.val.current := by simp [he]
        let child : FullNode m := some ⟨h.val.push u.1 u.2, Legal.advance h.property hm⟩
        have hmem : child ∈ (m h.val.current).attach.map
            (fun pb => some ⟨h.val.push pb.val.1 pb.val.2, Legal.advance h.property pb.property⟩) :=
          List.mem_map.mpr ⟨⟨u, hm⟩, List.mem_attach _ _, rfl⟩
        by_cases hc : rawClaim m h.val
        · exact ⟨none, by simp [rawMoves, he, hc]⟩
        · refine ⟨child, ?_⟩
          simp only [rawMoves, he, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, hc]
          exact hmem

theorem project_moves (m : BoardMoves Position) (potential : Position → Nat)
    (decreases : ∀ p pb, pb ∈ m p →
      if pb.2 then potential pb.1 < potential p else potential pb.1 ≤ potential p)
    (s : FullNode m) :
    (rawMoves m s).map (project m) = fullMoves m (project m s) := by
  cases s with
  | none => rfl
  | some h =>
    have allLe (pb : Position × Bool) (hm : pb ∈ m h.val.current) :
        potential pb.1 ≤ potential h.val.current := by
      have hc := decreases h.val.current pb hm
      cases he : pb.2 <;> simp [he] at hc <;> omega
    have claimEq : available m h.val.compress ↔ rawClaim m h.val :=
      claim_compress m potential h.val (h.property.potentials m potential decreases) allLe
    have mapChildren :
      ((m h.val.current).attach.map (fun pb =>
        (some ⟨h.val.push pb.val.1 pb.val.2, Legal.advance h.property pb.property⟩ : FullNode m))).map (project m)
       = (m h.val.current).map (fun pb => some (next h.val.compress pb.1 pb.2)) := by
      rw [List.map_map]
      change (m h.val.current).attach.map
        (fun pb => some ((h.val.push pb.val.1 pb.val.2).compress))
        = _
      simp only [compress_push]
      have he := congrArg (List.map (fun (pb : Position × Bool) =>
        some (next h.val.compress pb.1 pb.2))) (List.attach_map_subtype_val (m h.val.current))
      simpa [List.map_map, Function.comp_def] using he
    change (rawMoves m (some h)).map (project m) = fullMoves m (some h.val.compress)
    have hcur : h.val.compress.current = h.val.current := rfl
    by_cases he : (m h.val.current).isEmpty = true
    · simp [rawMoves, project, fullMoves, compress, he]
    · have hne : (m h.val.current).isEmpty = false := by
        cases hb : (m h.val.current).isEmpty <;> simp_all
      by_cases hc : rawClaim m h.val
      · have hac := claimEq.mpr hc
        simpa only [rawMoves, project, Option.map, fullMoves, hcur, hne,
          Bool.false_eq_true, ↓reduceIte, hc, hac, List.map_cons] using
          congrArg (List.cons (none : Node Position)) mapChildren
      · have hac : ¬ available m h.val.compress := fun h => hc (claimEq.mp h)
        simpa only [rawMoves, project, Option.map, fullMoves, hcur, hne,
          Bool.false_eq_true, ↓reduceIte, hc, hac] using mapChildren

/-- Full legal move logs and clipped, phase-only histories are bisimilar
for finite forced wins and losses, with no cap pruning applied yet. -/
theorem trace_forces_iff (m : BoardMoves Position) (potential : Position → Nat)
    (decreases : ∀ p pb, pb ∈ m p →
      if pb.2 then potential pb.1 < potential p else potential pb.1 ≤ potential p)
    (goal : Goal) (s : FullNode m) :
    Forces (traceArena m) goal s ↔ Forces (fullArena m) goal (project m s) :=
  forces_of_projection (traceArena m) (fullArena m) (project m)
    (fun _ => rfl) (project_moves m potential decreases) goal s

#print axioms trace_forces_iff

end ClassicGames.History.Trace

