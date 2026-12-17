import HistoryFixture

namespace ClassicGames.Retrograde

/-- Finite lower and upper bounds on a forcing claim. Unexpanded leaves
are treated as false for the lower bound and true for the upper bound. -/
def clipped {S : Type} (g : Arena S) (unknown : Bool) :
    Nat → Goal → S → Bool
  | n, goal, s =>
    match g.terminal s with
    | some v => decide (v = goal.value)
    | none =>
      match n with
      | 0 => unknown
      | k+1 =>
        match goal with
        | .win => (g.moves s).any (clipped g unknown k .loss)
        | .loss => (g.moves s).all (clipped g unknown k .win)

theorem clipped_lower {S : Type} (g : Arena S) (n : Nat) (goal : Goal) (s : S) :
    clipped g false n goal s = true → Forces g goal s := by
  induction n generalizing goal s with
  | zero =>
    intro h
    cases ht : g.terminal s with
    | none => simp [clipped, ht] at h
    | some v => cases goal <;> exact .terminal (ht.trans (congrArg some (by simpa [clipped, ht] using h)))
  | succ n ih =>
    intro h
    cases ht : g.terminal s with
    | some v => cases goal <;> exact .terminal (ht.trans (congrArg some (by simpa [clipped, ht] using h)))
    | none =>
      cases goal with
      | win =>
        have hh : (g.moves s).any (clipped g false n .loss) = true := by simpa [clipped, ht] using h
        obtain ⟨t, hm, hv⟩ := List.any_eq_true.mp hh
        exact .winStep ht hm (ih .loss t hv)
      | loss =>
        have hh : (g.moves s).all (clipped g false n .win) = true := by simpa [clipped, ht] using h
        exact .lossStep ht (fun t hm => ih .win t (List.all_eq_true.mp hh t hm))

theorem clipped_upper {S : Type} (g : Arena S) (n : Nat) (goal : Goal) (s : S) :
    Forces g goal s → clipped g true n goal s = true := by
  intro h
  induction h generalizing n with
  | @terminal goal s ht => cases n <;> cases goal <;> simp [clipped, ht]
  | @winStep s t ht hm _ ih =>
    cases n with
    | zero => simp [clipped, ht]
    | succ k =>
      have hw := List.any_eq_true.mpr ⟨t, hm, ih k⟩
      simpa [clipped, ht] using hw
  | @lossStep s ht _ ih =>
    cases n with
    | zero => simp [clipped, ht]
    | succ k =>
      have hl := List.all_eq_true.mpr (fun t hm => ih t hm k)
      simpa [clipped, ht] using hl

end ClassicGames.Retrograde

namespace ClassicGames.Checkers.HistoryOutcome

open History Retrograde HistoryFixture

-- Dark squares: a1=28, b2=24, d2=25, e1=30, f2=26, e3=22.
def start := pos 28 25 .white
def afterOne := pos 28 30 .red
def afterTwo := pos 24 30 .white
def middleA := pos 24 25 .red
def thirdB := pos 24 26 .red
def fourthB := pos 28 26 .white
def fifthB := pos 28 22 .red
def sixthB := pos 24 22 .white

def seed : Trace Position := ⟨start, []⟩
def shared := (seed.push afterOne false).push afterTwo false
def a := (((((shared.push middleA false).push start false).push afterOne false).push afterTwo false).push middleA false)
def b := (((((shared.push thirdB false).push fourthB false).push fifthB false).push sixthB false).push middleA false)

private theorem step {h : Trace Position} (legal : Trace.Legal historyMoves h)
    (t : Position) (hm : (t,false) ∈ historyMoves h.current) :
    Trace.Legal historyMoves (h.push t false) :=
  Trace.Legal.advance (pb := (t,false)) legal hm

private theorem legalShared : Trace.Legal historyMoves shared :=
  step (step (Trace.Legal.init start) afterOne (by decide +kernel)) afterTwo (by decide +kernel)

theorem legalA : Trace.Legal historyMoves a :=
  step (step (step (step (step legalShared middleA (by decide +kernel))
    start (by decide +kernel)) afterOne (by decide +kernel))
    afterTwo (by decide +kernel)) middleA (by decide +kernel)

theorem legalB : Trace.Legal historyMoves b :=
  step (step (step (step (step legalShared thirdB (by decide +kernel))
    fourthB (by decide +kernel)) fifthB (by decide +kernel))
    sixthB (by decide +kernel)) middleA (by decide +kernel)

def nodeA : FullNode := some ⟨a, legalA⟩
def nodeB : FullNode := some ⟨b, legalB⟩
def rules := Trace.traceArena historyMoves

theorem sameBoardAndClock : a.current = b.current ∧
    rawQuiet (a.log.map Prod.snd) = 7 ∧ rawQuiet (b.log.map Prod.snd) = 7 := by decide +kernel

theorem drawA : fullValue nodeA = .draw := by
  apply (full_value_correct nodeA).2.2.mpr
  exact ⟨fun h => by
    have hi := clipped_upper rules 4 .win nodeA h
    have hc : clipped rules true 4 .win nodeA = false := by decide +kernel
    rw [hc] at hi
    contradiction,
    fun h => by
    have hi := clipped_upper rules 4 .loss nodeA h
    have hc : clipped rules true 4 .loss nodeA = false := by decide +kernel
    rw [hc] at hi
    contradiction⟩

theorem lossB : fullValue nodeB = .loss := by
  apply (full_value_correct nodeB).2.1.mpr
  apply clipped_lower rules 4 .loss nodeB
  decide +kernel

/-- A cache keyed only by board, side to move and quiet clock cannot be
sound for all legal endgame-start traces in this model. -/
theorem noBoardClockCache
    (cache : Position → Nat → Value)
    (sound : ∀ h : {h : Trace Position // Trace.Legal historyMoves h},
      cache h.val.current (rawQuiet (h.val.log.map Prod.snd)) = fullValue (some h)) :
    False := by
  have ha := sound ⟨a, legalA⟩
  have hb := sound ⟨b, legalB⟩
  change cache a.current (rawQuiet (a.log.map Prod.snd)) = fullValue nodeA at ha
  change cache b.current (rawQuiet (b.log.map Prod.snd)) = fullValue nodeB at hb
  rw [sameBoardAndClock.1, sameBoardAndClock.2.1, drawA] at ha
  rw [sameBoardAndClock.2.2, lossB] at hb
  have conflict := ha.symm.trans hb
  contradiction

#print axioms noBoardClockCache
#print axioms drawA
#print axioms lossB
end ClassicGames.Checkers.HistoryOutcome
