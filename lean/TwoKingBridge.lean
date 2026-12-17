import Board
import TwoKings

namespace ClassicGames.Checkers

def boardAgrees (a b : Square) : Bool :=
  if a = b then true else
    let viaBoard := twoKingMoves a b
    let specialized := (TwoKings.legalMoves (TwoKings.pack a.val b.val)).map Fin.val
    viaBoard.length == specialized.length &&
      viaBoard.all (fun n => specialized.contains n) &&
      specialized.all (fun n => viaBoard.contains n)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem row0 : ∀ b : Square, boardAgrees 0 b = true := by decide +kernel
theorem row1 : ∀ b : Square, boardAgrees 1 b = true := by decide +kernel
theorem row2 : ∀ b : Square, boardAgrees 2 b = true := by decide +kernel
theorem row3 : ∀ b : Square, boardAgrees 3 b = true := by decide +kernel
theorem row4 : ∀ b : Square, boardAgrees 4 b = true := by decide +kernel
theorem row5 : ∀ b : Square, boardAgrees 5 b = true := by decide +kernel
theorem row6 : ∀ b : Square, boardAgrees 6 b = true := by decide +kernel
theorem row7 : ∀ b : Square, boardAgrees 7 b = true := by decide +kernel
theorem row8 : ∀ b : Square, boardAgrees 8 b = true := by decide +kernel
theorem row9 : ∀ b : Square, boardAgrees 9 b = true := by decide +kernel
theorem row10 : ∀ b : Square, boardAgrees 10 b = true := by decide +kernel
theorem row11 : ∀ b : Square, boardAgrees 11 b = true := by decide +kernel
theorem row12 : ∀ b : Square, boardAgrees 12 b = true := by decide +kernel
theorem row13 : ∀ b : Square, boardAgrees 13 b = true := by decide +kernel
theorem row14 : ∀ b : Square, boardAgrees 14 b = true := by decide +kernel
theorem row15 : ∀ b : Square, boardAgrees 15 b = true := by decide +kernel
theorem row16 : ∀ b : Square, boardAgrees 16 b = true := by decide +kernel
theorem row17 : ∀ b : Square, boardAgrees 17 b = true := by decide +kernel
theorem row18 : ∀ b : Square, boardAgrees 18 b = true := by decide +kernel
theorem row19 : ∀ b : Square, boardAgrees 19 b = true := by decide +kernel
theorem row20 : ∀ b : Square, boardAgrees 20 b = true := by decide +kernel
theorem row21 : ∀ b : Square, boardAgrees 21 b = true := by decide +kernel
theorem row22 : ∀ b : Square, boardAgrees 22 b = true := by decide +kernel
theorem row23 : ∀ b : Square, boardAgrees 23 b = true := by decide +kernel
theorem row24 : ∀ b : Square, boardAgrees 24 b = true := by decide +kernel
theorem row25 : ∀ b : Square, boardAgrees 25 b = true := by decide +kernel
theorem row26 : ∀ b : Square, boardAgrees 26 b = true := by decide +kernel
theorem row27 : ∀ b : Square, boardAgrees 27 b = true := by decide +kernel
theorem row28 : ∀ b : Square, boardAgrees 28 b = true := by decide +kernel
theorem row29 : ∀ b : Square, boardAgrees 29 b = true := by decide +kernel
theorem row30 : ∀ b : Square, boardAgrees 30 b = true := by decide +kernel
theorem row31 : ∀ b : Square, boardAgrees 31 b = true := by decide +kernel

theorem allTwoKingSuccessorsAgree (a b : Square) : boardAgrees a b = true := by
  have h : a.val = 0 ∨ a.val = 1 ∨ a.val = 2 ∨ a.val = 3 ∨ a.val = 4 ∨ a.val = 5 ∨ a.val = 6 ∨ a.val = 7 ∨ a.val = 8 ∨ a.val = 9 ∨ a.val = 10 ∨ a.val = 11 ∨ a.val = 12 ∨ a.val = 13 ∨ a.val = 14 ∨ a.val = 15 ∨ a.val = 16 ∨ a.val = 17 ∨ a.val = 18 ∨ a.val = 19 ∨ a.val = 20 ∨ a.val = 21 ∨ a.val = 22 ∨ a.val = 23 ∨ a.val = 24 ∨ a.val = 25 ∨ a.val = 26 ∨ a.val = 27 ∨ a.val = 28 ∨ a.val = 29 ∨ a.val = 30 ∨ a.val = 31 := by omega
  rcases h with h0 | h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13 | h14 | h15 | h16 | h17 | h18 | h19 | h20 | h21 | h22 | h23 | h24 | h25 | h26 | h27 | h28 | h29 | h30 | h31
  · have he : a = (0 : Square) := Fin.ext h0
    simpa only [he] using row0 b
  · have he : a = (1 : Square) := Fin.ext h1
    simpa only [he] using row1 b
  · have he : a = (2 : Square) := Fin.ext h2
    simpa only [he] using row2 b
  · have he : a = (3 : Square) := Fin.ext h3
    simpa only [he] using row3 b
  · have he : a = (4 : Square) := Fin.ext h4
    simpa only [he] using row4 b
  · have he : a = (5 : Square) := Fin.ext h5
    simpa only [he] using row5 b
  · have he : a = (6 : Square) := Fin.ext h6
    simpa only [he] using row6 b
  · have he : a = (7 : Square) := Fin.ext h7
    simpa only [he] using row7 b
  · have he : a = (8 : Square) := Fin.ext h8
    simpa only [he] using row8 b
  · have he : a = (9 : Square) := Fin.ext h9
    simpa only [he] using row9 b
  · have he : a = (10 : Square) := Fin.ext h10
    simpa only [he] using row10 b
  · have he : a = (11 : Square) := Fin.ext h11
    simpa only [he] using row11 b
  · have he : a = (12 : Square) := Fin.ext h12
    simpa only [he] using row12 b
  · have he : a = (13 : Square) := Fin.ext h13
    simpa only [he] using row13 b
  · have he : a = (14 : Square) := Fin.ext h14
    simpa only [he] using row14 b
  · have he : a = (15 : Square) := Fin.ext h15
    simpa only [he] using row15 b
  · have he : a = (16 : Square) := Fin.ext h16
    simpa only [he] using row16 b
  · have he : a = (17 : Square) := Fin.ext h17
    simpa only [he] using row17 b
  · have he : a = (18 : Square) := Fin.ext h18
    simpa only [he] using row18 b
  · have he : a = (19 : Square) := Fin.ext h19
    simpa only [he] using row19 b
  · have he : a = (20 : Square) := Fin.ext h20
    simpa only [he] using row20 b
  · have he : a = (21 : Square) := Fin.ext h21
    simpa only [he] using row21 b
  · have he : a = (22 : Square) := Fin.ext h22
    simpa only [he] using row22 b
  · have he : a = (23 : Square) := Fin.ext h23
    simpa only [he] using row23 b
  · have he : a = (24 : Square) := Fin.ext h24
    simpa only [he] using row24 b
  · have he : a = (25 : Square) := Fin.ext h25
    simpa only [he] using row25 b
  · have he : a = (26 : Square) := Fin.ext h26
    simpa only [he] using row26 b
  · have he : a = (27 : Square) := Fin.ext h27
    simpa only [he] using row27 b
  · have he : a = (28 : Square) := Fin.ext h28
    simpa only [he] using row28 b
  · have he : a = (29 : Square) := Fin.ext h29
    simpa only [he] using row29 b
  · have he : a = (30 : Square) := Fin.ext h30
    simpa only [he] using row30 b
  · have he : a = (31 : Square) := Fin.ext h31
    simpa only [he] using row31 b

#print axioms allTwoKingSuccessorsAgree
end ClassicGames.Checkers
