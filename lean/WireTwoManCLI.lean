import WireTwoMan

open ClassicGames.Checkers.Wire

def main (args : List String) : IO Unit := do
  let [p4,pR,pW,pSeed] := args |
    throw (IO.userError "usage: wire-two-man CHK1 CHK3/CHK5 CHK6 CHK7")
  let (rk,seed) ← IO.ofExcept (loadTwoMan (← IO.FS.readBinFile pSeed))
  unless seed.size == signatureExpected rk do throw (IO.userError "wrong CHK7 seed size")
  let (r, ownR, red) ← IO.ofExcept (loadMixed (← IO.FS.readBinFile pR))
  unless r == .red && ownR == rk do throw (IO.userError "wrong red-man promotion dependency")
  let (w, ownW, white) ← IO.ofExcept (loadMixed (← IO.FS.readBinFile pW))
  unless w == .white && ownW == 3-rk do
    throw (IO.userError "wrong white-man promotion dependency")
  let (b4,k4,four) ← IO.ofExcept (parse (← IO.FS.readBinFile p4))
  unless b4 == 4 && !k4 do throw (IO.userError "wrong four-piece capture dependency")
  IO.println s!"Parsed {seed.size} seed rows."
  (← IO.getStdout).flush
  let (n,e,l,r,w) ← IO.ofExcept (scanTwoMan rk four red white seed)
  IO.println s!"Accepted {n} states, {e} unique transitions, {l} captures to smaller material, {r} red promotions and {w} white promotions."
