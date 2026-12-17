import WireClock

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: wire-clock CHK4")
  let data ← IO.FS.readBinFile path
  IO.println s!"Checking {data.size} bytes of board and clock certificates."
  (← IO.getStdout).flush
  let (n,e,risk) ← IO.ofExcept (ClassicGames.Checkers.Wire.checkClockFile data)
  IO.println s!"Accepted {n} states and {e} transitions; largest verified quiet lead = {risk}."
