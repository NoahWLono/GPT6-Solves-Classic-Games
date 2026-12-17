import Std

namespace ClassicGames.Checkers

abbrev Square := Fin 32

inductive Side where
  | red | white
  deriving BEq, DecidableEq, Repr

def Side.other : Side → Side
  | .red => .white
  | .white => .red

theorem Side.other_other (s : Side) : s.other.other = s := by cases s <;> rfl

inductive Kind where
  | man | king
  deriving BEq, DecidableEq, Repr

inductive Cell where
  | empty
  | piece (side : Side) (kind : Kind)
  deriving BEq, DecidableEq, Repr

abbrev Board := Vector Cell 32

structure Position where
  board : Board
  turn : Side
  deriving DecidableEq, Repr

/-- A move contains squares visited by the moving piece, excluding the origin.
    Captures include the jumped squares in order. -/
structure Move where
  origin : Square
  landings : List Square
  captures : List Square
  next : Position
  deriving DecidableEq, Repr

def sqs : List Square := List.finRange 32

def row (q : Square) : Nat := q.val / 4
def col (q : Square) : Nat := 2 * (q.val % 4) + ((row q + 1) % 2)

def atSquare (r c : Int) : Option Square :=
  if 0 ≤ r ∧ r < 8 ∧ 0 ≤ c ∧ c < 8 ∧ (r+c) % 2 = 1 then
    if h : 4*r.toNat+c.toNat/2 < 32 then some ⟨_,h⟩ else none
  else none

def offset (q : Square) (dr dc : Int) : Option Square :=
  atSquare (Int.ofNat (row q) + dr) (Int.ofNat (col q) + dc)

def dirs : Side → Kind → List (Int × Int)
  | .red, .man => [(1,-1),(1,1)]
  | .white, .man => [(-1,-1),(-1,1)]
  | _, .king => [(-1,-1),(-1,1),(1,-1),(1,1)]

def isCrown (s : Side) (q : Square) : Bool :=
  row q == (if s == .red then 7 else 0)

def landingKind (s : Side) (k : Kind) (q : Square) : Kind :=
  if k == .man && isCrown s q then .king else k

def put (b : Board) (q : Square) (p : Cell) : Board := b.set q.val p q.isLt

def vacancy (b : Board) (q : Square) : Bool := b.get q == .empty

def enemy (b : Board) (s : Side) (q : Square) : Bool :=
  match b.get q with
  | .empty => false
  | .piece p _ => p == s.other

def jumpTargets (b : Board) (s : Side) (k : Kind) (q : Square) :
    List (Square × Square) :=
  (dirs s k).filterMap fun (dr,dc) => do
    let m ← offset q dr dc
    let d ← offset q (2*dr) (2*dc)
    if enemy b s m && vacancy b d then some (m,d) else none

structure Tail where
  endBoard : Board
  landings : List Square
  captures : List Square

def captureTails (s : Side) (k : Kind) : Nat → Board → Square → List Tail
  | 0,b,q => if (jumpTargets b s k q).isEmpty then [⟨b,[],[]⟩] else []
  | n+1,b,q =>
    let choices := jumpTargets b s k q
    if choices.isEmpty then [⟨b,[],[]⟩] else
      choices.flatMap fun (m,d) =>
        let k' := landingKind s k d
        let b' := put (put (put b q .empty) m .empty) d (.piece s k')
        if k == .man && k' == .king then [⟨b',[d],[m]⟩] else
          (captureTails s k n b' d).map fun t =>
            ⟨t.endBoard,d::t.landings,m::t.captures⟩

def captureMoves (p : Position) : List Move :=
  sqs.flatMap fun q =>
    match p.board.get q with
    | .piece s k =>
      if s == p.turn then
        (captureTails s k 32 p.board q).filterMap fun t =>
          if t.captures.isEmpty then none
          else some ⟨q,t.landings,t.captures,⟨t.endBoard,p.turn.other⟩⟩
      else []
    | .empty => []

def quietMoves (p : Position) : List Move :=
  sqs.flatMap fun q =>
    match p.board.get q with
    | .piece s k =>
      if s == p.turn then
        (dirs s k).filterMap fun (dr,dc) => do
          let d ← offset q dr dc
          if vacancy p.board d then
            let b' := put (put p.board q .empty) d (.piece s (landingKind s k d))
            some ⟨q,[d],[],⟨b',p.turn.other⟩⟩
          else none
      else []
    | .empty => []

def moves (p : Position) : List Move :=
  let captures := captureMoves p
  if captures.isEmpty then quietMoves p else captures

theorem forced_capture (p : Position) (h : (captureMoves p).isEmpty = false) :
    moves p = captureMoves p := by simp [moves, h]

def start : Position :=
  ⟨Vector.ofFn fun q =>
    if row q < 3 then .piece .red .man
    else if 5 ≤ row q then .piece .white .man
    else .empty, .red⟩

def perft : Nat → Position → Nat
  | 0,_ => 1
  | n+1,p => ((moves p).map fun m => perft n m.next).sum

/-- Small kernel-computed opening regressions. These validate examples,
    not general correctness of the move generator. -/
theorem openingOne : perft 1 start = 7 := by decide +kernel
theorem openingTwo : perft 2 start = 49 := by decide +kernel
theorem openingThree : perft 3 start = 302 := by decide +kernel
theorem coordinatesRoundTrip :
    ∀ q : Square, atSquare (Int.ofNat (row q)) (Int.ofNat (col q)) = some q := by
  decide +kernel

def twoKings (a b : Square) : Position :=
  ⟨Vector.ofFn fun s =>
    if s = a then .piece .red .king
    else if s = b then .piece .white .king
    else .empty, .red⟩

/-- Side-normalized successor IDs for differential testing. -/
def twoKingMoves (a b : Square) : List Nat :=
  (moves (twoKings a b)).map fun m =>
    if !m.captures.isEmpty then 1024 else
      match m.landings.getLast? with
      | some d => 32*b.val+d.val
      | none => 1025

def twoKingRows : List (Nat × List Nat) :=
  sqs.flatMap fun a =>
    sqs.filterMap fun b =>
      if a = b then none else some (32*a.val+b.val,(twoKingMoves a b).mergeSort (· ≤ ·))

end ClassicGames.Checkers
