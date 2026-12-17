import WireSixKings
import FlatWire
open ClassicGames.Checkers.Wire

def main (args : List String) : IO Unit := do
  let [dep,path] := args | throw (IO.userError "usage: check-six CHK2-or-CHIX CK10")
  let (rk,rows) ← IO.ofExcept (loadSix (← IO.FS.readBinFile path))
  unless rows.size == sixExpected do throw (IO.userError "wrong CK10 row count")
  let data ← IO.FS.readBinFile dep
  let lookup ← if read32 data 0 == 0x58494843 then do
      let five ← IO.ofExcept (loadFlatKings data)
      unless five.size == expected 5 true do throw (IO.userError "wrong five-king index count")
      pure (flatLookup five)
    else do
      let (bound,kings,five) ← IO.ofExcept (parse data)
      unless bound == 5 && kings do throw (IO.userError "wrong five-king dependency")
      pure five.get?
  IO.println s!"Parsed {rows.size} six-king rows."
  (← IO.getStdout).flush
  let (n,e,c) ← IO.ofExcept (scanSixWith rk lookup rows)
  IO.println s!"Accepted {n} states, {e} unique transitions, including {c} captures into smaller material."
