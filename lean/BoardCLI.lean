import Board

def main (args : List String) : IO Unit := do
  let ds := if args.isEmpty then [1,2,3,4,5,6,7,8] else args.filterMap String.toNat?
  for d in ds do
    IO.println s!"{d}: {ClassicGames.Checkers.perft d ClassicGames.Checkers.start}"
