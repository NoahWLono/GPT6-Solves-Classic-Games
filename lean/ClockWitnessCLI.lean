import WireClock
import LiveHistoryCut

namespace ClassicGames.Checkers.Wire

open Retrograde History

structure WitnessRow where
  entry : Entry
  chooseKey : Nat

abbrev WitnessRows := Std.HashMap Nat WitnessRow

def getNat (s : String) : Except String Nat :=
  match s.toNat? with
  | none => .error s!"invalid integer: {s}"
  | some n => .ok n

def parseWitness (data : String) : Except String (Nat × WitnessRows) := do
  let header :: tl := data.splitOn "\n" | throw "empty witness CSV"
  unless header == "key,tag,rank,lead,choice" do throw "invalid witness header"
  let mut table : WitnessRows := {}
  let mut root := none
  for line in tl do
    if line.isEmpty then continue
    let [a,b,c,d,e] := line.splitOn "," | throw "invalid witness row"
    let key ← getNat a
    let rank ← getNat c
    let lead ← getNat d
    let choice ← getNat e
    let label ← if b == "W" then pure Value.win else if b == "L" then pure Value.loss
      else throw "witness rows must be decisive"
    if root.isNone then root := some key
    if table.contains key then throw "duplicate witness key"
    table := table.insert key ⟨⟨label,rank,lead⟩,choice⟩
  let some rootKey := root | throw "empty witness CSV"
  return (rootKey,table)

/-- Witnesses may start with six pieces. Every decoded board is still
required to re-encode to the original canonical key. -/
def witnessDecode (key : Nat) : Option Position := do
  if key < 2^43 then decode key else do
    let board ← decodeCells 6 (key/2) blank
    let p : Position := ⟨board,if key%2 == 0 then .red else .white⟩
    if encode p == key then some p else none

def verifyWitness (root : Nat) (rows : WitnessRows) : Except String (Nat × Nat × Nat × Nat) := do
  let some start := rows.get? root | throw "witness root missing"
  unless start.entry.outcome == .win do throw "witness root is not winning"
  let mut edges := 0
  let mut maxLead := 0
  let validEdge := fun (parent : Entry) (goal : Value) (pb : Position × Bool) =>
    match rows.get? (encode pb.1) with
    | none => false
    | some child =>
      child.entry.outcome == goal && child.entry.rank < parent.rank &&
        (pb.2 || child.entry.lead + 1 ≤ parent.lead)
  for (key,r) in rows do
    let some p := witnessDecode key | throw s!"invalid witness key {key}"
    unless r.entry.lead < quietLimit do throw s!"overlong quiet streak at {key}"
    maxLead := max maxLead r.entry.lead
    match (boardArena liveMoves).terminal p with
    | some v =>
      unless v == r.entry.outcome && r.entry.rank == 0 && r.entry.lead == 0 do
        throw s!"bad terminal at {key}"
    | none =>
      let ms := liveMoves p
      if r.entry.outcome == .win then
        unless ms.any (fun pb => encode pb.1 == r.chooseKey && validEdge r.entry .loss pb) do
          throw s!"bad selected action at {key}"
        edges := edges + 1
      else
        unless ms.all (validEdge r.entry .win) do
          throw s!"bad or missing opponent response at {key}"
        edges := edges + ms.length
  return (rows.size,edges,start.entry.rank,maxLead)

/-- A supplied trace starts from a board, not a guessed compressed state.
Replay each labelled edge, including irreversible progress. -/
def readTrace (data : String) : Except String (State Position) := do
  let first :: rest := (data.splitOn "\n").filter (!·.isEmpty) | throw "empty witness trace"
  let key ← getNat first
  let some p := witnessDecode key | throw "invalid initial trace key"
  let mut st := initial p
  for line in rest do
    let [k,b] := line.splitOn "," | throw "expected trace row key,progress"
    let key ← getNat k
    let some p := witnessDecode key | throw "invalid later trace key"
    let progress ← if b == "1" then pure true else if b == "0" then pure false else throw "invalid progress bit"
    unless (liveMoves st.current).any (fun pb => encode pb.1 == key && pb.2 == progress) do
      throw "illegal trace transition or incorrect progress bit"
    st := next st p progress
  return st

def verifyGuard (rows : WitnessRows) (st : State Position) : Bool :=
  let outside := rows.fold (fun best _ row => max best row.entry.rank) 0 + 1
  let rank := fun p => ((rows.get? (encode p)).map (·.entry.rank)).getD outside
  let lead := fun p => ((rows.get? (encode p)).map (·.entry.lead)).getD quietLimit
  liveGuard rank lead st

end ClassicGames.Checkers.Wire

def main (args : List String) : IO Unit := do
  let file :: trace := args | throw (IO.userError "usage: check witness.csv [trace.txt]")
  unless trace.length ≤ 1 do throw (IO.userError "usage: check witness.csv [trace.txt]")
  let (root,rows) ← IO.ofExcept (ClassicGames.Checkers.Wire.parseWitness (← IO.FS.readFile file))
  let (n,e,rank,limit) ← IO.ofExcept (ClassicGames.Checkers.Wire.verifyWitness root rows)
  IO.println s!"Root {root}: rank={rank}; checked {n} selected-policy states and {e} required actions; maximum quiet lead={limit}."
  if let [log] := trace then
    let st ← IO.ofExcept (ClassicGames.Checkers.Wire.readTrace (← IO.FS.readFile log))
    unless ClassicGames.Checkers.Wire.encode st.current == root do
      throw (IO.userError "trace does not end at the witness root")
    unless ClassicGames.Checkers.Wire.verifyGuard rows st do
      throw (IO.userError "guard declined reuse; no history value certified")
    IO.println s!"Accepted the winning policy from this legal trace (quiet ply count {st.quiet})."
