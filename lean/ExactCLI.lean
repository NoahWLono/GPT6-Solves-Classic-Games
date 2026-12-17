import Exact

open ClassicGames.Checkers

def main : IO Unit := do
  let a := exactValue captureFixture
  let b := exactValue cappedFixture
  IO.println s!"Forced adjacent capture: {repr a}"
  IO.println s!"Outside capture range at the quiet cap: {repr b}"
  if a != .win || b != .draw then throw (IO.userError "unexpected fixture result")
