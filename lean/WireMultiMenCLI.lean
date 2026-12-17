import WireMultiMen
open ClassicGames.Checkers.Wire

def main (args : List String) : IO Unit := do
  let [p4,pr,pw,ps] := args |
    throw (IO.userError "usage: check-multi CHK1 red-crowns white-crowns CHK9")
  let (m,rows) ← IO.ofExcept (loadMulti (← IO.FS.readBinFile ps))
  unless rows.size == multiExpected m do throw (IO.userError "wrong CHK9 row count")
  let (mr,red) ← IO.ofExcept (loadPromotion (← IO.FS.readBinFile pr))
  unless mr == redPromote m do throw (IO.userError "wrong red-crowning dependency")
  let (mw,white) ← IO.ofExcept (loadPromotion (← IO.FS.readBinFile pw))
  unless mw == whitePromote m do throw (IO.userError "wrong white-crowning dependency")
  let (n4,k4,four) ← IO.ofExcept (parse (← IO.FS.readBinFile p4))
  unless n4 == 4 && !k4 do throw (IO.userError "expected four-piece capture dependency")
  IO.println s!"Parsed {rows.size} mixed multi-men rows."
  (← IO.getStdout).flush
  let (n,e,c,r,w) ← IO.ofExcept (scanMulti m four red white rows)
  IO.println s!"Accepted {n} states, {e} unique transitions, {c} captures, {r} red promotions and {w} white promotions."
