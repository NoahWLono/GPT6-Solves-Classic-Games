import WireMixed

open ClassicGames.Checkers.Wire

def main (args : List String) : IO Unit := do
  let [p4,p5,pM] := args | throw (IO.userError "usage: wire-mixed CHK1 CHK2 CHK3-or-CHK5-or-CHK6")
  let (b4,k4,four) ← IO.ofExcept (parse (← IO.FS.readBinFile p4))
  let (b5,k5,kings) ← IO.ofExcept (parse (← IO.FS.readBinFile p5))
  unless b4 == 4 && !k4 && b5 == 5 && k5 do throw (IO.userError "invalid dependency slices")
  let (side, own, mixed) ← IO.ofExcept (loadMixed (← IO.FS.readBinFile pM))
  IO.println s!"Parsed dependency tables and {mixed.size} mixed-slice rows (same-colour kings: {own})."
  (← IO.getStdout).flush
  let (n,e,c) ← IO.ofExcept (scanMixed side own four kings mixed)
  IO.println s!"Accepted {n} states, {e} unique transitions, including {c} cross-slice edges."
