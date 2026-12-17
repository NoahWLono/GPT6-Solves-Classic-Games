import ClockSupport

namespace ClassicGames.Checkers.Wire.TwoManFresh

open History Retrograde

/- An explicit strategy for a five-piece starting board with two men.
The finite evidence is checked by the kernel; no native compiler axiom. -/
def rows : List (Nat × Entry) := [
  (68749201205, ⟨.win, 5, 1⟩),
  (68749204030, ⟨.loss, 4, 0⟩),
  (72524241471, ⟨.win, 3, 1⟩),
  (72524372543, ⟨.win, 1, 0⟩),
  (74692926014, ⟨.loss, 2, 0⟩),
  (583868230, ⟨.loss, 0, 0⟩),
  (74722385729, ⟨.win, 1, 0⟩),
  (583868262, ⟨.loss, 0, 0⟩)
]

def certificate : Support := rows.filterMap fun (k,e) => (decode k).map fun p => (p,e)

def root : Position := (decode 68749201205).getD ⟨blank,.red⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem decodedEveryRow : certificate.length = 8 := by decide +kernel

theorem verified : supportCheck liveMoves certificate = true := by decide +kernel

theorem rootWins : Forces (fullArena liveMoves) .win (some (initial root)) :=
  support_force liveMoves certificate verified root .win (by decide +kernel)

#print axioms decodedEveryRow
#print axioms verified
#print axioms rootWins
end ClassicGames.Checkers.Wire.TwoManFresh
