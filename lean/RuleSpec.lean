import CaptureSpec

namespace ClassicGames.Checkers

/-- The geometric conditions for one legal hop, independent of filter order. -/
def JumpGeometry (b : Board) (s : Side) (k : Kind) (q m d : Square) : Prop :=
  ∃ dr dc : Int, (dr,dc) ∈ dirs s k ∧
    offset q dr dc = some m ∧ offset q (2*dr) (2*dc) = some d ∧
    enemy b s m = true ∧ vacancy b d = true

theorem jumpTargets_iff {b s k q m d} :
    (m,d) ∈ jumpTargets b s k q ↔ JumpGeometry b s k q m d := by
  refine ⟨jumpTarget_facts,?_⟩
  rintro ⟨dr,dc,hD,hM,hT,hE,hV⟩
  apply List.mem_filterMap.mpr
  exact ⟨(dr,dc), hD, by simp [hM,hT,hE,hV]⟩

def captureRecord (p : Position) (q : Square) (t : Tail) : Move :=
  ⟨q,t.landings,t.captures,⟨t.endBoard,p.turn.other⟩⟩

def quietRecord (p : Position) (k : Kind) (q d : Square) : Move :=
  ⟨q,[d],[],⟨put (put p.board q .empty) d
    (.piece p.turn (landingKind p.turn k d)),p.turn.other⟩⟩

def CaptureTurn (p : Position) (m : Move) : Prop :=
  ∃ q k t, p.board.get q = .piece p.turn k ∧
    CaptureSeq p.turn k p.board q t ∧ t.captures ≠ [] ∧ m = captureRecord p q t

def QuietTurn (p : Position) (m : Move) : Prop :=
  ∃ q k d dr dc, p.board.get q = .piece p.turn k ∧
    (dr,dc) ∈ dirs p.turn k ∧ offset q dr dc = some d ∧
    p.board.get d = .empty ∧ m = quietRecord p k q d

def LegalTurn (p : Position) (m : Move) : Prop :=
  CaptureTurn p m ∨ ((¬ ∃ t, CaptureTurn p t) ∧ QuietTurn p m)

theorem side_beq {s t : Side} : (s == t) = true ↔ s = t := by
  cases s <;> cases t <;> decide

theorem vacant_iff {b : Board} {d : Square} : vacancy b d = true ↔ b.get d = .empty :=
  ⟨vacancy_get, fun h => by rw [vacancy,h]; rfl⟩

theorem captureMoves_correct {p : Position} {m : Move} :
    m ∈ captureMoves p ↔ CaptureTurn p m := by
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨q,_,hm⟩ := List.mem_flatMap.mp h
    cases hp : p.board.get q with
    | empty => simp [hp] at hm
    | piece s k =>
      by_cases hh : (s == p.turn) = true
      · have hside := side_beq.mp hh
        subst s
        simp only [hp,hh,if_pos] at hm
        obtain ⟨t,ht,he⟩ := List.mem_filterMap.mp hm
        cases hc : t.captures with
        | nil => simp [hc] at he
        | cons c cs =>
          refine ⟨q,k,t,hp,(no_capture_truncation p.turn k p.board q hp t).mp ht,by simp [hc],?_⟩
          simpa [captureRecord,hc] using he.symm
      · simp [hp,hh] at hm
  · rintro ⟨q,k,t,hq,ht,hne,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨q,sqsComplete q,?_⟩
    have hs : (p.turn == p.turn) = true := side_beq.mpr rfl
    simp only [hq,hs,if_pos]
    apply List.mem_filterMap.mpr
    refine ⟨t,(no_capture_truncation p.turn k p.board q hq t).mpr ht,?_⟩
    cases hc : t.captures with
    | nil => contradiction
    | cons c cs => simp [hc,captureRecord]

theorem quietMoves_correct {p : Position} {m : Move} :
    m ∈ quietMoves p ↔ QuietTurn p m := by
  refine ⟨?_,?_⟩
  · intro h
    obtain ⟨q,_,hm⟩ := List.mem_flatMap.mp h
    cases hp : p.board.get q with
    | empty => simp [hp] at hm
    | piece s k =>
      by_cases hh : (s == p.turn) = true
      · have hside := side_beq.mp hh
        subst s
        simp only [hp,hh,if_pos] at hm
        obtain ⟨⟨dr,dc⟩,hdir,h⟩ := List.mem_filterMap.mp hm
        cases he : offset q dr dc with
        | none => simp [he] at h
        | some d =>
          simp [he] at h
          obtain ⟨hv,rfl⟩ := h
          exact ⟨q,k,d,dr,dc,hp,hdir,he,vacancy_get hv,rfl⟩
      · simp [hp,hh] at hm
  · rintro ⟨q,k,d,dr,dc,hq,hd,he,hv,rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨q,sqsComplete q,?_⟩
    have hs : (p.turn == p.turn) = true := side_beq.mpr rfl
    simp only [hq,hs,if_pos]
    exact List.mem_filterMap.mpr ⟨(dr,dc), hd, by simp [he,vacant_iff.mpr hv,quietRecord]⟩

theorem forced_capture_equiv (p : Position) :
    (captureMoves p).isEmpty = true ↔ ¬ ∃ t, CaptureTurn p t := by
  constructor
  · intro he h
    obtain ⟨t,ht⟩ := h
    have hm := captureMoves_correct.mpr ht
    cases hl : captureMoves p <;> simp_all
  · intro h
    cases hl : captureMoves p with
    | nil => rfl
    | cons t ts =>
      have hm : t ∈ captureMoves p := by simp [hl]
      exact False.elim (h ⟨t,captureMoves_correct.mp hm⟩)

theorem moves_correct {p : Position} {m : Move} :
    m ∈ moves p ↔ LegalTurn p m := by
  by_cases h : (captureMoves p).isEmpty = true
  · have hn := (forced_capture_equiv p).mp h
    have hc : ¬ CaptureTurn p m := fun hm => hn ⟨m,hm⟩
    simp [moves,h,LegalTurn,hn,hc,quietMoves_correct]
  · have hn : ¬ (¬ ∃ t, CaptureTurn p t) := fun hm => h ((forced_capture_equiv p).mpr hm)
    simp [moves,h,LegalTurn,hn,captureMoves_correct]

#print axioms moves_correct
end ClassicGames.Checkers
