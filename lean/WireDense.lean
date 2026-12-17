import WireTwoMan
import DenseRank

namespace ClassicGames.Checkers.Wire

open Retrograde

/-- Read the unique men and ordered king squares directly from a board.
Returning none sends the lookup to the previously verified dependencies. -/
def seedLayout (p : Position) : Option DenseRank.Layout := do
  let mut r := 32
  let mut w := 32
  let mut a := 32
  let mut b := 32
  let mut c := 32
  for q in sqs do
    match p.board.get q with
    | .empty => pure ()
    | .piece .red .man =>
      if r != 32 then return ← none
      r := q.val
    | .piece .white .man =>
      if w != 32 then return ← none
      w := q.val
    | .piece .red .king => return ← none
    | .piece .white .king =>
      if a == 32 then a := q.val
      else if b == 32 then b := q.val
      else if c == 32 then c := q.val
      else return ← none
  if r < 28 && 4 ≤ w && w < 32 && c < 32 then
    return ⟨r,w,a,b,c, if p.turn == .red then 0 else 1⟩
  else none

def packedEntry (cache : ByteArray) (p : Position) : Option Entry := do
  let l ← seedLayout p
  let v ← cache[DenseRank.layoutAddress l]?
  let n := v.toNat
  let lab ← match n % 4 with
    | 0 => some Value.draw
    | 1 => some Value.win
    | 2 => some Value.loss
    | _ => none
  return ⟨lab,n/4,0⟩

/-- The raw file need not be inflated into a hash map. Check strict rank
agreement with the dense file, distinct addresses, move closure and the
same game-theoretic row predicate as the regular checker. -/
def scanDense (four red white : Rows) (raw cache : ByteArray) :
    Except String (Nat × Nat) := do
  unless raw.size == 8+12*seedExpected && read32 raw 0 == 0x374b4843 && read32 raw 4 == 0 do
    throw "invalid dense replay CHK7 source"
  unless cache.size == seedExpected do throw "wrong dense cache size"
  let lookup := fun p =>
    (packedEntry cache p).orElse fun _ =>
      let k := encode p
      if k < 2^36 then four.get? k else (red.get? k).orElse fun _ => white.get? k
  let table : Table Position :=
    ⟨fun p => (lookup p).map (·.outcome) |>.getD .draw,
     fun p => (lookup p).map (·.rank) |>.getD 0⟩
  let mut seen := ByteArray.mk (Array.replicate seedExpected 0)
  let mut edges := 0
  for i in [:seedExpected] do
    let offset := 8+12*i
    let key := read32 raw offset + (2^32) * read32 raw (offset+4)
    let word := read32 raw (offset+8)
    let some p := decode key | throw s!"invalid dense replay key {key}"
    let some l := seedLayout p | throw s!"wrong material for dense replay key {key}"
    let address := DenseRank.layoutAddress l
    unless address < seedExpected && seen[address]! == 0 do throw s!"colliding dense address {address}"
    unless word == cache[address]!.toNat && word % 4 != 3 do
      throw s!"dense cache changed rating at CHK7 key {key}"
    seen := seen.set! address 1
    let succ := (children p).eraseDups
    unless succ.all (fun p => (lookup p).isSome) do throw s!"missing dense successor of {key}"
    unless checkAt arena table p do throw s!"dense certificate rejected at {key}"
    if (terminal p).isSome && word / 4 != 0 then throw s!"nonzero dense terminal rank at {key}"
    edges := edges+succ.length
  return (seedExpected,edges)

end ClassicGames.Checkers.Wire
