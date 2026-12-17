import WireMultiMen

namespace ClassicGames.Checkers.Wire
open Retrograde

def decodeSix (key : Nat) : Option Position := do
  let board ← decodeCells 6 (key/2) blank
  let p : Position := ⟨board, if key % 2 == 0 then .red else .white⟩
  if encode p == key then some p else none

theorem decodeSix_canonical (key : Nat) (p : Position) (h : decodeSix key = some p) :
    encode p = key := by
  unfold decodeSix at h
  cases hd : decodeCells 6 (key / 2) blank with
  | none => simp [hd] at h
  | some b =>
    let q : Position := ⟨b, if key%2 == 0 then .red else .white⟩
    rw [hd] at h
    change (if encode q == key then some q else none) = some p at h
    split at h
    · rename_i eq
      have ep := Option.some.inj h
      exact ep ▸ (by simpa using eq)
    · contradiction

def loadSix (data : ByteArray) : Except String (Nat × Rows) := do
  let rk := read32 data 4
  unless data.size ≥ 8 && read32 data 0 == 0x30314b43 && (rk == 1 || rk == 5) do
    throw "invalid CK10 mode"
  let (_,_,rows) ← parse ((data.set! 0 67 |>.set! 1 72 |>.set! 2 75 |>.set! 3 50).set! 4 5)
  return (rk,rows)

def sixExpected := 2*choose 32 6*6

theorem sixCount : sixExpected = 10874304 := by decide +kernel

def scanSixWith (rk : Nat) (five : Nat → Option Entry) (rows : Rows) : Except String (Nat × Nat × Nat) := do
  unless rows.size == sixExpected do throw "wrong CK10 row count"
  unless materialCoverage rows sqs 0 0 rk (6-rk) 1 do throw "CK10 coverage failure"
  let lookup := fun k => if k < 2^43 then five k else rows.get? k
  let mut edges := 0
  let mut captures := 0
  for (key,v) in rows do
    let some p := decodeSix key | throw s!"invalid CK10 key {key}"
    unless pieceCount p.board == 6 && kingsOnly p.board &&
        countOf p.board (.piece .red .king) == rk do throw s!"wrong CK10 material at {key}"
    let succ := children p
    let term := terminalWith p succ
    let keys := succ.map encode
    let mut ratings : Array Entry := #[]
    for k in keys do
      let some e := lookup k | throw s!"missing CK10 boundary position {k}"
      ratings := ratings.push e
    let distinct := keys.eraseDups
    edges := edges + distinct.length
    captures := captures + (distinct.filter (· < 2^43)).length
    unless checkKnown term v ratings.toList do throw s!"invalid CK10 proof at {key}"
    if term.isSome && v.rank != 0 then throw s!"nonzero CK10 terminal rank at {key}"
  return (rows.size,edges,captures)

def scanSix (rk : Nat) (five rows : Rows) : Except String (Nat × Nat × Nat) :=
  scanSixWith rk five.get? rows

#print axioms decodeSix_canonical
#print axioms sixCount
end ClassicGames.Checkers.Wire
