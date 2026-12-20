import DoubleSix.SwitchData

/-! Replay including all roll menus and all reachable pairs. -/
namespace DoubleSix.Endgame.Switch
open DoubleSix.Bear (rolls)
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

theorem start : Covers book.toChart mover (1,1) := by decide +kernel

theorem menus_ok : ∀ i < 20, ∀ r ∈ rolls, Covers book.toChart i r := by
  decide +kernel

theorem rows_ok : ∀ i < 20, ∀ j < 20, book.known i j → book.correct i j := by
  decide +kernel

theorem verified : book.Check where
  pos := by decide +kernel
  moves := menus_ok
  values i j h := rows_ok i h.1 j h.2.1 h

#print axioms verified
end DoubleSix.Endgame.Switch
