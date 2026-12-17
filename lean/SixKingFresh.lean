import WireSixKings
import ClockSupport

namespace ClassicGames.Checkers.Wire.SixKingFresh
open History Retrograde

def rows : List (Nat × Entry) := [
  (8868617230191, ⟨.win, 5, 1⟩),
  (8868617230222, ⟨.loss, 4, 0⟩),
  (72524211599, ⟨.win, 3, 2⟩),
  (72524735886, ⟨.loss, 2, 1⟩),
  (72524406671, ⟨.win, 1, 0⟩),
  (72524537743, ⟨.win, 1, 0⟩),
  (72524739983, ⟨.win, 1, 0⟩),
  (72524741007, ⟨.win, 1, 0⟩),
  (584033166, ⟨.loss, 0, 0⟩),
  (567256974, ⟨.loss, 0, 0⟩),
  (566599494, ⟨.loss, 0, 0⟩),
  (566599510, ⟨.loss, 0, 0⟩)
]

def certificate : Support := rows.filterMap fun (k,e) => (decodeSix k).map fun p => (p,e)
def root : Position := (decodeSix 8868617230191).getD ⟨blank,.red⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem sixPieceRoot : pieceCount root.board = 6 := by decide +kernel
theorem decoded : certificate.length = 12 := by decide +kernel
theorem checked : supportCheck liveMoves certificate = true := by decide +kernel
theorem win : Forces (fullArena liveMoves) .win (some (initial root)) :=
  support_force liveMoves certificate checked root .win (by decide +kernel)

#print axioms sixPieceRoot
#print axioms checked
#print axioms win
end ClassicGames.Checkers.Wire.SixKingFresh
