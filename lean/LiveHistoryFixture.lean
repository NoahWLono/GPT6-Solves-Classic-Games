import LiveSupport
import GuardedExact
import HistoryOutcome
import WireClock

namespace ClassicGames.Checkers.LiveHistoryFixture

open History Retrograde HistoryFixture

def a := pos 0 1 .white
def b := pos 0 6 .red
def c := pos 4 6 .white
def d := pos 4 1 .red
def root := pos 0 5 .red
def after := ((historyMoves root).headD (root,false)).1

def h0 : Trace Position := ⟨a,[]⟩
def oldTrace := ((((h0.push b false).push c false).push d false).push a false).push root false

private theorem step {h : Trace Position} (legal : Trace.Legal historyMoves h)
    (t : Position) (hm : (t,false) ∈ historyMoves h.current) :
    Trace.Legal historyMoves (h.push t false) :=
  .advance (pb := (t,false)) legal hm

theorem legalOld : Trace.Legal historyMoves oldTrace :=
  step (step (step (step (step (.init a) b (by decide +kernel))
    c (by decide +kernel)) d (by decide +kernel)) a (by decide +kernel)) root (by decide +kernel)

def certRows : ClassicGames.Checkers.Wire.Support :=
  [(root,⟨.win,1,1⟩),(after,⟨.loss,0,0⟩)]

open ClassicGames.Checkers.Wire

def older := oldTrace.compress

theorem oldGuardRejects : ¬ QuietFresh (liveTable certRows).rank (supportLead certRows) older := by
  intro h
  have nonunique : ¬ (older.current :: older.prior).Nodup := by decide +kernel
  exact nonunique h.unique

theorem liveGuardPasses :
    liveGuard (liveTable certRows).rank (supportLead certRows) older = true := by
  decide +kernel

theorem compressedWin : Forces (fullArena historyMoves) .win (some older) :=
  support_live_force historyMoves certRows (by decide +kernel) older .win
    liveGuardPasses (by decide +kernel)

theorem traceWin : Forces (Trace.traceArena historyMoves) .win (some ⟨oldTrace,legalOld⟩) := by
  apply (Trace.trace_forces_iff historyMoves measure measure_link .win _).2
  exact compressedWin

/-- The earlier draw-vs-loss regression has a doubled legal successor
below the losing position's rank. The guard must not reuse that loss. -/
def regressionRank (p : Position) : Nat :=
  if p = HistoryOutcome.start then 3 else if p = HistoryOutcome.middleA then 4 else 6

theorem rejectsGenuineDraw : liveGuard regressionRank regressionRank HistoryOutcome.a.compress = false := by
  decide +kernel

theorem guardSeparates :
    liveGuard regressionRank regressionRank HistoryOutcome.b.compress = true := by
  decide +kernel

theorem guardedOldWin : guardedValue certRows (some ⟨oldTrace,legalOld⟩) = .win := by
  decide +kernel

#print axioms oldGuardRejects
#print axioms liveGuardPasses
#print axioms traceWin
#print axioms rejectsGenuineDraw
#print axioms guardSeparates
end ClassicGames.Checkers.LiveHistoryFixture
