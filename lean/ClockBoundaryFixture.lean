import HistoryOutcome

namespace ClassicGames.Checkers.ClockBoundaryFixture

open History Retrograde
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def board (a b c d white : Square) (turn : Side) : Position :=
  ⟨put (put (put (put (put (Vector.replicate 32 .empty) a (.piece .red .king))
    b (.piece .red .king)) c (.piece .red .king)) d (.piece .red .king))
    white (.piece .white .king), turn⟩

-- Red a3,c1,b4,d4; White a1. Square numbering is row-major from a8.
def s := board 20 29 16 17 28 .white
def pre := board 20 25 16 17 28 .red
def p := board 20 29 16 17 24 .red
def q := board 20 25 16 17 24 .white
def tail := board 20 29 21 17 24 .white
def atEdge := board 20 29 21 17 28 .red
def blocked := board 20 24 21 17 28 .white
def control := board 20 29 21 14 28 .white

abbrev At (p : Position) :=
  {h : Trace Position // Trace.Legal historyMoves h ∧ h.current = p}

def beginAt (p : Position) : At p := ⟨⟨p,[]⟩, .init p, rfl⟩

def quietStep {p q : Position} (h : At p) (ok : (q,false) ∈ historyMoves p) : At q :=
  ⟨h.val.push q false,
    Trace.Legal.advance (pb := (q,false)) h.property.1 (by simpa only [h.property.2] using ok), rfl⟩

theorem prep : (s,false) ∈ historyMoves pre := by decide +kernel
theorem sp : (p,false) ∈ historyMoves s := by decide +kernel
theorem pq : (q,false) ∈ historyMoves p := by decide +kernel
theorem qp0 : (pre,false) ∈ historyMoves q := by decide +kernel
theorem pTail : (tail,false) ∈ historyMoves p := by decide +kernel
theorem tailEdge : (atEdge,false) ∈ historyMoves tail := by decide +kernel
theorem edgeBlock : (blocked,false) ∈ historyMoves atEdge := by decide +kernel
theorem edgeControl : (control,false) ∈ historyMoves atEdge := by decide +kernel

def lap (h : At p) : At p := quietStep (quietStep (quietStep (quietStep h pq) qp0) prep) sp

def toBoundary (h : At s) : At atEdge :=
  quietStep (quietStep ((List.replicate 19 ()).foldl (fun h _ => lap h)
    (quietStep h sp)) pTail) tailEdge

def a : At atEdge := toBoundary (beginAt s)
def b : At atEdge := toBoundary (quietStep (beginAt pre) prep)

def node {p : Position} (h : At p) : FullNode := some ⟨h.val, h.property.1⟩

theorem clockEdges : rawQuiet (a.val.log.map Prod.snd) = 79 ∧
    rawQuiet (b.val.log.map Prod.snd) = 80 := by decide +kernel

theorem quietBlockingMove :
    Trace.rawTerminal historyMoves (node (quietStep a edgeBlock)) = some .loss ∧
    Trace.rawTerminal historyMoves (node (quietStep b edgeBlock)) = some .loss := by
  decide +kernel

theorem saturatedClaimControl :
    none ∈ fullMoves historyMoves (some (quietStep b edgeControl).val.compress) := by
  decide +kernel

theorem quietWinsBoth :
    fullValue (node a) = .win ∧ fullValue (node b) = .win := by
  constructor
  · apply (full_value_correct (node a)).1.mpr
    exact clipped_lower (Trace.traceArena historyMoves) 1 .win (node a) (by decide +kernel)
  · apply (full_value_correct (node b)).1.mpr
    exact clipped_lower (Trace.traceArena historyMoves) 1 .win (node b) (by decide +kernel)

theorem exhaustedQuietTerminalPreserved :
    some (quietStep b edgeBlock).val.compress ∈
      prunedMoves historyMoves (some b.val.compress) := by decide +kernel

theorem exhaustedQuietNonterminalPruned :
    some (quietStep b edgeControl).val.compress ∈ fullMoves historyMoves (some b.val.compress) ∧
    some (quietStep b edgeControl).val.compress ∉ prunedMoves historyMoves (some b.val.compress) := by
  decide +kernel

#print axioms quietWinsBoth
#print axioms exhaustedQuietTerminalPreserved
#print axioms exhaustedQuietNonterminalPruned
end ClassicGames.Checkers.ClockBoundaryFixture
