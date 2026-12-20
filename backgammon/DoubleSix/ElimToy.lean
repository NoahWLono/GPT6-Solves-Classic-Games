import DoubleSix.ElimSolve

/-! Executable tests of symbolic elimination. For the cube example
the variables are r (false) and the maximizer's owned price (true).
It will suffice to optimize two necessary inequalities and certify
attainment separately in the original six-price system. -/
namespace DoubleSix.Coin
open DoubleSix.Piecewise DoubleSix.Eliminate

abbrev E := Expr Bool

def r : E := .state false
def x : E := .state true

/-- x ≤ 1/2 + (3/2) min((3-4r)/7, -r/2+3x/2). -/
def test : E :=
  .add x (.add (.number (-1/2))
    (.scale (-3/2) (.pick true
      (.add (.number (3/7)) (.scale (-4/7) r))
      (.add (.scale (-1/2) r) (.scale (3/2) x)))))

def point : Bool → ℚ := maximize false [true] test

/-- Feasible set [-6,-2] ∪ {3/2}. The right component is isolated. -/
def isolated : E :=
  .pick true (.add r (.number 2)) (.pick false (.add r (.number (-3/2)))
    (.add (.number (3/2)) (.scale (-1) r)))

/-- A flat interval [-6,2] followed by a strict violation. -/
def level : E := .pick false (.number 0) (.add r (.number (-2)))
def bad : E := .add (.number 1) (.pick false x (.scale (-1) x))

#eval (point false,point true)
#eval maximize false [] isolated false
#eval maximize false [] level false
#eval accepts false [true] bad

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem computed : point false = 18/17 ∧ point true = 4/17 := by decide +kernel

set_option maxRecDepth 4096 in
theorem isolated_test : maximize false [] isolated false = 3/2 := by decide +kernel
theorem level_test : maximize false [] level false = 2 := by decide +kernel
theorem rejection : accepts false [true] bad = false := by decide +kernel

#print axioms computed
end DoubleSix.Coin
