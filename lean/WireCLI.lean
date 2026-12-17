import WireCoverage

open ClassicGames.Checkers.Wire

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "usage: wire CERTIFICATE")
  let data ← IO.FS.readBinFile path
  let (bound,kingSlice,rows) ← IO.ofExcept (parse data)
  IO.println s!"Parsed {rows.size} certificate rows for <= {bound} pieces{if kingSlice then " (kings only)" else ""}."
  (← IO.getStdout).flush
  let (n,e) ← IO.ofExcept (scan bound kingSlice rows)
  let visit := if kingSlice then kingCoverage else coverage
  unless visit rows ClassicGames.Checkers.sqs bound 1 do
    throw (IO.userError "missing canonical board in independent coverage traversal")
  IO.println s!"Accepted {n} states and {e} unique legal transitions."
