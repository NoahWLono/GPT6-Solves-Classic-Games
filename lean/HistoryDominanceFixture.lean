import HistoryDominance
import HistoryOutcome

namespace ClassicGames.Checkers.HistoryDominanceFixture
open History Retrograde HistoryFixture HistoryOutcome

def lap (h : Trace Position) :=
  (((h.push s0 false).push s1 false).push s2 false).push s3 false

private theorem legalLap {h : Trace Position} (legal : Trace.Legal historyMoves h)
    (hc : h.current = s3) : Trace.Legal historyMoves (lap h) :=
  .advance (.advance (.advance (.advance legal (pb := (s0,false))
    (by rw [hc]; exact path30)) path01) path12) path23

def h11 := lap h7
def h15 := lap h11

theorem legal11 : Trace.Legal historyMoves h11 := legalLap validLoop rfl
theorem legal15 : Trace.Legal historyMoves h15 := legalLap legal11 rfl

theorem failed_third_claim_monotonicity :
    visits h7.compress s0 = 2 ∧ visits h11.compress s0 = 3 ∧
    available historyMoves h7.compress ∧ ¬ available historyMoves h11.compress := by decide +kernel

/-- Compare every counter, not just the counter whose claim disappears. -/
theorem more_visits_on_actual_lap :
    h7.compress.current = h11.compress.current ∧ h7.compress.quiet ≤ h11.compress.quiet ∧
      ∀ p, visits h7.compress p ≤ visits h11.compress p := by
  refine ⟨rfl, by decide +kernel, ?_⟩
  intro p
  have h : s3 :: h11.compress.prior = [s3,s2,s1,s0] ++ (s3 :: h7.compress.prior) := by
    decide +kernel
  unfold visits
  change (List.filter (· = p) (s3 :: h7.compress.prior)).length ≤
    (List.filter (· = p) (s3 :: h11.compress.prior)).length
  rw [h, List.filter_append, List.length_append]
  omega

theorem fixture_not_matched_AB :
    ¬ Matched (Trace.project historyMoves nodeA) (Trace.project historyMoves nodeB) := by
  intro h
  have hl := full_value_decisive_reuse .loss h lossB
  rw [drawA] at hl
  contradiction

theorem fixture_not_matched_BA :
    ¬ Matched (Trace.project historyMoves nodeB) (Trace.project historyMoves nodeA) := by
  intro h
  -- The result difference alone does not rule out this direction; a
  -- concrete count does. The longer history can genuinely favor a draw.
  have he := h.2.2 middleA
  change 3 ≤ visits b.compress middleA ∨ visits b.compress middleA = visits a.compress middleA at he
  have hn : ¬ (3 ≤ visits b.compress middleA ∨ visits b.compress middleA = visits a.compress middleA) := by decide +kernel
  exact hn he

theorem repeated_loop_check :
    saferCheck h11.compress h15.compress = true ∧
    saferCheck h15.compress h11.compress = false ∧
    saferCheck h7.compress h11.compress = false := by decide +kernel

theorem loop_cache_direction :
    reuseLabel h15.compress h11.compress .win = some .win ∧
    reuseLabel h11.compress h15.compress .win = none ∧
    reuseLabel h11.compress h15.compress .draw = some .draw ∧
    reuseLabel h15.compress h11.compress .draw = none := by decide +kernel

theorem exact_outcome_conflict_is_cache_miss :
    reuseLabel a.compress b.compress .draw = none ∧
    reuseLabel b.compress a.compress .loss = none := by decide +kernel

#print axioms exact_outcome_conflict_is_cache_miss
#print axioms repeated_loop_check
#print axioms loop_cache_direction
#print axioms failed_third_claim_monotonicity
#print axioms more_visits_on_actual_lap
#print axioms fixture_not_matched_AB
#print axioms fixture_not_matched_BA

end ClassicGames.Checkers.HistoryDominanceFixture
