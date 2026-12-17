import WireCoverage

namespace ClassicGames.Checkers.Wire

open Retrograde

def loadMixed (data : ByteArray) : Except String (Side × Nat × Rows) := do
  unless data.size ≥ 8 do throw "truncated mixed-slice header"
  let magic := read32 data 0
  let material := read32 data 4
  let (side, own) ←
    if magic == 0x334b4843 && material == 5 then pure (Side.red, 0)
    else if magic == 0x354b4843 && 1 ≤ material && material ≤ 3 then pure (.red, material)
    else if magic == 0x364b4843 && material ≤ 3 then pure (.white, material)
    else throw "invalid CHK3/CHK5/CHK6 mixed-slice header"
  let (_,_,rows) ← parse ((data.set! 3 50).set! 4 5)
  return (side, own, rows)

def manCode (side : Side) : Nat := if side == .red then 0 else 2

def redKings (side : Side) (own : Nat) : Nat := if side == .red then own else 4-own

def countOf (b : Board) (p : Cell) : Nat := (b.toArray.filter (· == p)).size

def inMixed (side : Side) (rk : Nat) (p : Position) : Bool :=
  pieceCount p.board == 5 &&
    countOf p.board (.piece side .man) == 1 &&
    countOf p.board (.piece .red .king) == rk &&
    countOf p.board (.piece .white .king) == 4-rk &&
    sqs.all (fun q => validPieceAt (p.board.get q) q)

/-- Independently enumerate canonical keys for both players to move. -/
def mixedCoverage (rows : Rows) (side : Side) : List Square → Nat → Nat → Bool → Nat → Bool
  | [], r, w, m, acc => if r == 0 && w == 0 && m then bothTurns rows acc else true
  | q::qs, r, w, m, acc =>
    if r + w + (if m then 0 else 1) > qs.length+1 then true else
    if r == 0 && w == 0 && m then bothTurns rows acc else
    mixedCoverage rows side qs r w m acc &&
      (if r == 0 then true else mixedCoverage rows side qs (r-1) w m (128*acc+4*q.val+1)) &&
      (if w == 0 then true else mixedCoverage rows side qs r (w-1) m (128*acc+4*q.val+3)) &&
      (if m || !validPieceAt (.piece side .man) q then true else mixedCoverage rows side qs r w true (128*acc+4*q.val+manCode side))

/-- Canonical layouts for exactly the requested material. The Boolean records
whether the unique man of the given colour has already appeared in the prefix. -/
inductive MixedLayout (side : Side) : List Square → Nat → Nat → Bool → Nat → Nat → Prop where
  | done {qs p} : MixedLayout side qs 0 0 true p p
  | skip {q qs r w m p k} :
      0 < r + w + (if m then 0 else 1) →
      MixedLayout side qs r w m p k → MixedLayout side (q::qs) r w m p k
  | red {q qs r w m p k} :
      MixedLayout side qs r w m (128*p+4*q.val+1) k →
      MixedLayout side (q::qs) (r+1) w m p k
  | white {q qs r w m p k} :
      MixedLayout side qs r w m (128*p+4*q.val+3) k →
      MixedLayout side (q::qs) r (w+1) m p k
  | man {q qs r w p k} :
      validPieceAt (.piece side .man) q = true → MixedLayout side qs r w true (128*p+4*q.val+manCode side) k →
      MixedLayout side (q::qs) r w false p k

theorem mixed_layout_fits {side qs r w m p k} (h : MixedLayout side qs r w m p k) :
    r + w + (if m then 0 else 1) ≤ qs.length := by
  induction h <;> simp [List.length_cons] at * <;> omega

theorem mixed_coverage_complete (rows : Rows) {side qs r w m p k}
    (h : MixedLayout side qs r w m p k) (ok : mixedCoverage rows side qs r w m p = true) :
    bothTurns rows k = true := by
  have fits := mixed_layout_fits h
  induction h with
  | @done qs p =>
    cases qs <;> simpa [mixedCoverage] using ok
  | @skip q qs r w m p k pos sub ih =>
    have notDone : ¬ ((r = 0 ∧ w = 0) ∧ m = true) := by
      rintro ⟨⟨rfl,rfl⟩,rfl⟩
      simp at pos
    simp only [List.length_cons] at fits
    simp [mixedCoverage, notDone, Nat.not_lt.mpr fits, Bool.and_eq_true] at ok
    exact ih ok.1.1.1 (mixed_layout_fits sub)
  | @red q qs r w m p k sub ih =>
    simp only [List.length_cons] at fits
    simp [mixedCoverage, Nat.not_lt.mpr fits, Bool.and_eq_true] at ok
    exact ih ok.1.1.2 (mixed_layout_fits sub)
  | @white q qs r w m p k sub ih =>
    simp only [List.length_cons] at fits
    simp [mixedCoverage, Nat.not_lt.mpr fits, Bool.and_eq_true] at ok
    exact ih ok.1.2 (mixed_layout_fits sub)
  | @man q qs r w p k inside sub ih =>
    simp only [List.length_cons] at fits
    have hf : ¬ qs.length < r + w := by simp at fits; omega
    simp [mixedCoverage, hf, inside, Bool.and_eq_true] at ok
    exact ih ok.2 (mixed_layout_fits sub)

def mixedExpected (rk : Nat) : Nat :=
  -- Choose one of 28 man squares, 4 of the 31 remaining squares,
  -- then assign king colours; multiply by the two sides to move.
  2 * 28 * (31*30*29*28/24) * ([1,4,6,4] : List Nat)[rk]!

def crossLookup (four kings mixed : Rows) (key : Nat) : Option Entry :=
  if key < 2^36 then four.get? key else
  match mixed.get? key with
  | some e => some e
  | none => kings.get? key

def scanMixed (side : Side) (own : Nat) (four kings mixed : Rows) : Except String (Nat × Nat × Nat) := do
  let rk := redKings side own
  unless own ≤ 3 && mixed.size == mixedExpected own do throw "wrong mixed-slice row count"
  unless mixedCoverage mixed side sqs rk (4-rk) false 1 do throw "mixed-slice coverage failure"
  let lookup := crossLookup four kings mixed
  let table : Table Position :=
    ⟨fun p => (lookup (encode p)).map (·.outcome) |>.getD .draw,
     fun p => (lookup (encode p)).map (·.rank) |>.getD 0⟩
  let mut rows := 0
  let mut edges := 0
  let mut cross := 0
  for (key, e) in mixed do
    let some p := decode key | throw s!"invalid mixed-slice key: {key}"
    unless inMixed side rk p do throw s!"out-of-slice mixed key {key}"
    let succ := (children p).map encode |>.eraseDups
    for sk in succ do
      unless (lookup sk).isSome do throw s!"missing dependency {sk} for {key}"
      if !mixed.contains sk then cross := cross + 1
    unless checkAt arena table p do
      throw s!"bad mixed-slice W/L/D certificate at {key}: {repr e}; successors: {repr (succ.map fun sk => (sk, lookup sk))}"
    if (terminal p).isSome && e.rank != 0 then throw s!"nonzero mixed terminal rank at {key}"
    rows := rows + 1
    edges := edges + succ.length
  return (rows,edges,cross)

end ClassicGames.Checkers.Wire
