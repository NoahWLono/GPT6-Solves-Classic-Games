import Board
import Verifier

namespace ClassicGames.Checkers.Wire

open Retrograde

structure Entry where
  outcome : Value
  rank : Nat
  lead : Nat := 0
  deriving BEq, Repr

def cells : List Cell :=
  [.piece .red .man, .piece .red .king, .piece .white .man, .piece .white .king]

def cellOf : Nat → Cell
  | 0 => .piece .red .man
  | 1 => .piece .red .king
  | 2 => .piece .white .man
  | _ => .piece .white .king

def codeOf : Cell → Option Nat
  | .empty => none
  | .piece .red .man => some 0
  | .piece .red .king => some 1
  | .piece .white .man => some 2
  | .piece .white .king => some 3

def encode (p : Position) : Nat :=
  let board := sqs.foldl (fun acc q =>
    match codeOf (p.board.get q) with
    | none => acc
    | some code => 128 * acc + 4 * q.val + code) 1
  2 * board + if p.turn == .white then 1 else 0

def blank : Board := Vector.replicate 32 .empty

def decodeCells : Nat → Nat → Board → Option Board
  | 0,code,b => if code == 1 then some b else none
  | n+1,code,b => if code == 1 then some b else
    if code == 0 then none else
      let word := code % 128
      let q : Square := Fin.ofNat' 32 (word / 4)
      decodeCells n (code / 128) (put b q (cellOf (word % 4)))

def decode (key : Nat) : Option Position := do
  let board ← decodeCells 5 (key / 2) blank
  let p : Position := ⟨board,if key % 2 == 0 then .red else .white⟩
  if encode p == key then some p else none

def validPieceAt (c : Cell) (q : Square) : Bool :=
  match c with
  | .piece s .man => !isCrown s q
  | _ => true

def pieceCount (b : Board) : Nat := (b.toArray.filter (· != .empty)).size

def kingsOnly (b : Board) : Bool := b.toArray.all fun
  | .piece _ .man => false
  | _ => true

def candidate (p : Position) (limit : Nat) (onlyKings : Bool := false) : Bool :=
  let n := pieceCount p.board
  0 < n && n ≤ limit && (!onlyKings || kingsOnly p.board) && sqs.all (fun q => validPieceAt (p.board.get q) q)

def has (b : Board) (s : Side) : Bool := b.toArray.any fun
  | .empty => false
  | .piece side _ => side == s

/-- Synthetic one-sided boards are deliberately included in the bounded table.
    An absent side has already lost, regardless of supplied next player. -/
def children (p : Position) : List Position :=
  if has p.board p.turn && has p.board p.turn.other then (moves p).map (·.next) else []

def terminal (p : Position) : Option Value :=
  if !has p.board p.turn then some .loss else
  if !has p.board p.turn.other then some .win else
  if (children p).isEmpty then some .loss else none

def arena : Arena Position where
  moves := children
  terminal := terminal
  nonempty := by
    intro p h
    unfold terminal at h
    split at h
    · contradiction
    split at h
    · contradiction
    cases hkids : children p with
    | nil => simp [hkids] at h
    | cons t ts => exact ⟨t,by simp [hkids]⟩

abbrev Rows := Std.HashMap Nat Entry

def table (rows : Rows) : Table Position where
  label p := (rows.get? (encode p)).map (·.outcome) |>.getD .draw
  rank p := (rows.get? (encode p)).map (·.rank) |>.getD 0

def read32 (data : ByteArray) (i : Nat) : Nat :=
  data[i]!.toNat + 256*data[i+1]!.toNat + 65536*data[i+2]!.toNat + 16777216*data[i+3]!.toNat

def parse (data : ByteArray) : Except String (Nat × Bool × Rows) := do
  unless data.size ≥ 8 do throw "invalid CHK1/CHK2 header"
  let magic := read32 data 0
  let kingSlice := magic == 0x324b4843
  let clock := magic == 0x344b4843
  unless kingSlice || clock || magic == 0x314b4843 do throw "invalid CHK1/CHK2 header"
  let size := if kingSlice || clock then 12 else 8
  unless (data.size - 8) % size == 0 do throw "invalid record alignment"
  let bound := read32 data 4
  unless (if kingSlice then bound == 5 else 1 ≤ bound && bound ≤ 4) do
    throw "invalid material bound"
  let n := (data.size-8)/size
  let mut rows : Rows := Std.HashMap.emptyWithCapacity n
  for record in [:n] do
    let i := 8+size*record
    let key := read32 data i + (if kingSlice then (2^32) * read32 data (i+4) else 0)
    let word := read32 data (i + if kingSlice then 8 else 4)
    let lead := if clock then read32 data (i+8) else 0
    let v ← match word % 4 with
      | 0 => pure Value.draw
      | 1 => pure Value.win
      | 2 => pure Value.loss
      | _ => throw s!"invalid value tag at row {record}"
    if rows.contains key then throw s!"duplicate key at row {record}: {key}"
    rows := rows.insert key ⟨v,word/4,lead⟩
  return (bound,kingSlice,rows)

/-- Coefficients for the interior (four piece choices) and promotion
    squares (three choices). Count each legal colour-to-move separately. -/
def expected (bound : Nat) (kingSlice : Bool := false) : Nat :=
  let coeff := (List.range 32).foldl (fun old i =>
    let options := if kingSlice then 2 else if i < 4 || 28 ≤ i then 3 else 4
    List.zipWith (fun a b => a + options*b) old (0::old))
    (1 :: List.replicate bound 0)
  2 * ((coeff.drop 1).sum)

/-- Actual local certificate scan, independent of the producer's move
    generator. The underlying Win/Loss/Draw predicate is the proved verifier. -/
def scan (bound : Nat) (kingSlice : Bool) (rows : Rows) : Except String (Nat × Nat) := do
  unless rows.size == expected bound kingSlice do
    throw s!"wrong row count for material bound {bound}: {rows.size} vs {expected bound kingSlice}"
  let tab := table rows
  let mut edges := 0
  let mut count := 0
  for (key, entry) in rows do
    let some p := decode key | throw s!"noncanonical board key {key}"
    unless candidate p bound kingSlice do throw s!"out-of-slice board {key}"
    let successors := (children p).map encode |>.eraseDups
    unless successors.all rows.contains do throw s!"missing successor of {key}"
    unless checkAt arena tab p do throw s!"certificate condition failed at {key}"
    if (terminal p).isSome && entry.rank != 0 then throw s!"nonzero terminal rank at {key}"
    edges := edges + successors.length
    count := count + 1
  return (count,edges)

theorem knownCounts : (expected 1,expected 2,expected 3,expected 4) =
    (240,14184,536632,14722180) := by decide +kernel

theorem knownKingCount : expected 5 true = 14122240 := by decide +kernel

end ClassicGames.Checkers.Wire
