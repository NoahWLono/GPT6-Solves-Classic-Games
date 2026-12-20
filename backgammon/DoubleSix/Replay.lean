import DoubleSix.Fixture
namespace DoubleSix.Bear
set_option maxRecDepth 8192
set_option maxHeartbeats 16000000

theorem replay : ∀ a ∈ playing, ∀ b ∈ playing, check table a b = true := by
  decide +kernel

theorem empty : ∀ a ∈ playing, table a (0,0) = 0 := by decide +kernel

theorem sixes : table (6,6) (6,6) * 544195584 = 410592493 * scale := by decide +kernel

theorem singles : table (0,6) (0,6) * 16 = 13 * scale := by decide +kernel
#print axioms replay
end DoubleSix.Bear
