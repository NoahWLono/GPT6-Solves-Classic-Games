import DoubleSix.LastGraph

namespace DoubleSix.Last
open DoubleSix.Bear (rolls)

def mass (s : Pair) := (rolls.map (fun r => weight (selected s r))).sum

def row (p : Nat) := (List.range 26).all fun q =>
  let s := (p,q)
  weight s == 0 || decide (18 * weight s ≤ mass s)

theorem seeds : weight (25,6) = 4 ∧ weight (24,24) = 5 ∧ weight (24,13) = 4 :=
  by decide +kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

private theorem h0 : row 0 = true := by decide +kernel
private theorem h1 : row 1 = true := by decide +kernel
private theorem h2 : row 2 = true := by decide +kernel
private theorem h3 : row 3 = true := by decide +kernel
private theorem h4 : row 4 = true := by decide +kernel
private theorem h5 : row 5 = true := by decide +kernel
private theorem h6 : row 6 = true := by decide +kernel
private theorem h7 : row 7 = true := by decide +kernel
private theorem h8 : row 8 = true := by decide +kernel
private theorem h9 : row 9 = true := by decide +kernel
private theorem h10 : row 10 = true := by decide +kernel
private theorem h11 : row 11 = true := by decide +kernel
private theorem h12 : row 12 = true := by decide +kernel
private theorem h13 : row 13 = true := by decide +kernel
private theorem h14 : row 14 = true := by decide +kernel
private theorem h15 : row 15 = true := by decide +kernel
private theorem h16 : row 16 = true := by decide +kernel
private theorem h17 : row 17 = true := by decide +kernel
private theorem h18 : row 18 = true := by decide +kernel
private theorem h19 : row 19 = true := by decide +kernel
private theorem h20 : row 20 = true := by decide +kernel
private theorem h21 : row 21 = true := by decide +kernel
private theorem h22 : row 22 = true := by decide +kernel
private theorem h23 : row 23 = true := by decide +kernel
private theorem h24 : row 24 = true := by decide +kernel
private theorem h25 : row 25 = true := by decide +kernel

theorem matrix : (List.range 26).all row = true := by
  change ([0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25] : List Nat).all row = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25]

#print axioms matrix
end DoubleSix.Last
