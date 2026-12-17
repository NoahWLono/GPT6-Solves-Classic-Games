import WireSameMen
open ClassicGames.Checkers.Wire

def main (args : List String) : IO Unit := do
  let [pFour,pDep,pRows] := args | throw (IO.userError "usage: check-same CHK1 promotion CHK8")
  let (mode,rows) ← IO.ofExcept (loadSame (← IO.FS.readBinFile pRows))
  unless rows.size == sameExpected mode do throw (IO.userError "wrong CHK8 row count")
  let dep ← IO.FS.readBinFile pDep
  let promotion ← if mode.men == 2 then do
      let (side,own,promotion) ← IO.ofExcept (loadMixed dep)
      unless side == mode.side && own == mode.own+1 do throw (IO.userError "wrong one-man promotion signature")
      pure promotion
    else do
      let (d,promotion) ← IO.ofExcept (loadSame dep)
      unless d.side == mode.side && d.men+1 == mode.men && d.own == mode.own+1 do
        throw (IO.userError "wrong same-men promotion signature")
      pure promotion
  let (n,k,four) ← IO.ofExcept (parse (← IO.FS.readBinFile pFour))
  unless n == 4 && !k do throw (IO.userError "expected four-piece capture dependency")
  IO.println s!"Parsed {rows.size} same-colour-men rows."
  (← IO.getStdout).flush
  let (n,e,c,p) ← IO.ofExcept (scanSame mode four promotion rows)
  IO.println s!"Accepted {n} states, {e} unique transitions, {c} captures and {p} promotions."
