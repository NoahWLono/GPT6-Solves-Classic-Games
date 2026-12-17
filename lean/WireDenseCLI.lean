import WireDense

open ClassicGames.Checkers.Wire

def main (args : List String) : IO Unit := do
  let [p4,pR,pW,pSeed,pDense] := args |
    throw (IO.userError "usage: check-dense CHK1 CHK3 CHK6(3) CHK7 dense")
  let raw ← IO.FS.readBinFile pSeed
  let cache ← IO.FS.readBinFile pDense
  let (r, ownR, red) ← IO.ofExcept (loadMixed (← IO.FS.readBinFile pR))
  unless r == .red && ownR == 0 do throw (IO.userError "wrong red-man promotion dependency")
  let (w, ownW, white) ← IO.ofExcept (loadMixed (← IO.FS.readBinFile pW))
  unless w == .white && ownW == 3 do throw (IO.userError "wrong white-man promotion dependency")
  let (b4,k4,four) ← IO.ofExcept (parse (← IO.FS.readBinFile p4))
  unless b4 == 4 && !k4 do throw (IO.userError "wrong four-piece capture dependency")
  IO.println "Replaying directly against the packed ratings."
  (← IO.getStdout).flush
  let (n,e) ← IO.ofExcept (scanDense four red white raw cache)
  IO.println s!"Accepted {n} states and {e} unique transitions."
