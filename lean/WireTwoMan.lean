import WireMixed

namespace ClassicGames.Checkers.Wire

open Retrograde

def cost (r w : Bool) (k n : Nat) : Nat :=
  (if r then 0 else 1) + (if w then 0 else 1) + k + n

/-- Packed layouts with both colours of man and an exact count of each king. -/
inductive TwoManLayout : List Square → Bool → Bool → Nat → Nat → Nat → Nat → Prop where
  | done {qs p} : TwoManLayout qs true true 0 0 p p
  | skip {q qs r w k n p key} : 0 < cost r w k n →
      TwoManLayout qs r w k n p key → TwoManLayout (q::qs) r w k n p key
  | red {q qs w k n p key} : validPieceAt (.piece .red .man) q = true →
      TwoManLayout qs true w k n (128*p+4*q.val) key → TwoManLayout (q::qs) false w k n p key
  | white {q qs r k n p key} : validPieceAt (.piece .white .man) q = true →
      TwoManLayout qs r true k n (128*p+4*q.val+2) key → TwoManLayout (q::qs) r false k n p key
  | redKing {q qs r w k n p key} :
      TwoManLayout qs r w k n (128*p+4*q.val+1) key → TwoManLayout (q::qs) r w (k+1) n p key
  | king {q qs r w k n p key} :
      TwoManLayout qs r w k n (128*p+4*q.val+3) key → TwoManLayout (q::qs) r w k (n+1) p key

def twoManCoverage (rows : Rows) : List Square → Bool → Bool → Nat → Nat → Nat → Bool
  | [], r, w, k, n, p => if r && w && k == 0 && n == 0 then bothTurns rows p else true
  | q::qs, r, w, k, n, p =>
    if cost r w k n > qs.length+1 then true else
    if r && w && k == 0 && n == 0 then bothTurns rows p else
      twoManCoverage rows qs r w k n p &&
      (if r || !validPieceAt (.piece .red .man) q then true
        else twoManCoverage rows qs true w k n (128*p+4*q.val)) &&
      (if w || !validPieceAt (.piece .white .man) q then true
        else twoManCoverage rows qs r true k n (128*p+4*q.val+2)) &&
      (if k == 0 then true else twoManCoverage rows qs r w (k-1) n (128*p+4*q.val+1)) &&
      (if n == 0 then true else twoManCoverage rows qs r w k (n-1) (128*p+4*q.val+3))

theorem two_man_fits {qs r w k n p key} (h : TwoManLayout qs r w k n p key) :
    cost r w k n ≤ qs.length := by
  induction h <;> simp [cost] at * <;> omega

theorem two_man_coverage_complete (rows : Rows) {qs r w k n p key}
    (h : TwoManLayout qs r w k n p key)
    (ok : twoManCoverage rows qs r w k n p = true) : bothTurns rows key = true := by
  have fits := two_man_fits h
  induction h with
  | @done qs p => cases qs <;> simpa [twoManCoverage,cost] using ok
  | @skip q qs r w k n p key pos sub ih =>
    have nd : ¬ (((r = true ∧ w = true) ∧ k = 0) ∧ n = 0) := by
      rintro ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩
      simp [cost] at pos
    simp only [List.length_cons] at fits
    simp [twoManCoverage, Nat.not_lt.mpr fits, nd, Bool.and_eq_true] at ok
    exact ih ok.1.1.1.1 (two_man_fits sub)
  | @red q qs w k n p key legal sub ih =>
    simp only [List.length_cons] at fits
    simp [twoManCoverage, Nat.not_lt.mpr fits, legal, Bool.and_eq_true] at ok
    exact ih ok.1.1.1.2 (two_man_fits sub)
  | @white q qs r k n p key legal sub ih =>
    simp only [List.length_cons] at fits
    simp [twoManCoverage, Nat.not_lt.mpr fits, legal, Bool.and_eq_true] at ok
    exact ih ok.1.1.2 (two_man_fits sub)
  | @redKing q qs r w k n p key sub ih =>
    simp only [List.length_cons] at fits
    simp [twoManCoverage, Nat.not_lt.mpr fits, Bool.and_eq_true] at ok
    exact ih ok.1.2 (two_man_fits sub)
  | @king q qs r w k n p key sub ih =>
    simp only [List.length_cons] at fits
    simp [twoManCoverage, Nat.not_lt.mpr fits, Bool.and_eq_true] at ok
    exact ih ok.2 (two_man_fits sub)

def codeCount (b : Board) (qs : List Square) (c : Nat) : Nat :=
  (qs.filter fun q => codeOf (b.get q) == some c).length

theorem seed_count_sum (b : Board) (qs : List Square) :
    occupiedIn b qs = codeCount b qs 0 + codeCount b qs 1 +
      codeCount b qs 2 + codeCount b qs 3 := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    cases h : b.get q with
    | empty => simpa [codeCount, occupiedIn, h, codeOf] using ih
    | piece side kind =>
      cases side <;> cases kind <;>
        simp_all [codeCount, occupiedIn, h, codeOf] <;> omega

theorem codeCount_cons (b : Board) (q : Square) (qs : List Square) (c : Nat) :
    codeCount b (q::qs) c = codeCount b qs c + (if codeOf (b.get q) == some c then 1 else 0) := by
  unfold codeCount
  rw [List.filter_cons]
  split <;> simp

theorem seed_layout_of_board (b : Board) (qs : List Square) (r w : Bool) (k n p : Nat)
    (legal : ∀ q, q ∈ qs → validPieceAt (b.get q) q = true)
    (nr : codeCount b qs 0 = if r then 0 else 1)
    (nk : codeCount b qs 1 = k)
    (nw : codeCount b qs 2 = if w then 0 else 1)
    (nt : codeCount b qs 3 = n) :
    TwoManLayout qs r w k n p (qs.foldl (extend b) p) := by
  induction qs generalizing r w k n p with
  | nil =>
    cases r <;> cases w <;> simp [codeCount] at nr nk nw nt
    subst k
    subst n
    exact .done
  | cons q qs ih =>
    by_cases z : cost r w k n = 0
    · have hr : r = true := by cases r <;> simp [cost] at z ⊢
      have hw : w = true := by cases w <;> simp [cost] at z ⊢
      have hk : k = 0 := by simp [cost,hr,hw] at z; omega
      have hn : n = 0 := by simp [cost,hr,hw] at z; omega
      have hz : occupiedIn b (q::qs) = 0 := by
        rw [seed_count_sum, nr, nk, nw, nt]
        simp [hr,hw,hk,hn]
      rw [empty_fold b (q::qs) p hz, hr, hw, hk, hn]
      exact .done
    · have legalTail : ∀ z, z ∈ qs → validPieceAt (b.get z) z = true :=
        fun z hz => legal z (List.mem_cons_of_mem _ hz)
      have legalHead := legal q (by simp)
      cases h : b.get q with
      | empty =>
        simp [codeCount_cons, h, codeOf] at nr nk nw nt
        simp [extend,h,codeOf]
        exact .skip (Nat.pos_of_ne_zero z) (ih r w k n p legalTail nr nk nw nt)
      | piece side kind =>
        cases side <;> cases kind <;>
          simp [codeCount_cons, h, codeOf] at nr nk nw nt <;>
          simp [extend,h,codeOf]
        · have hr : r = false := by cases r <;> simp at nr ⊢
          have hz : codeCount b qs 0 = 0 := by simp [hr] at nr; exact nr
          rw [hr]
          exact .red (by simpa [h] using legalHead) (ih true w k n _ legalTail hz nk nw nt)
        · rw [← nk]
          exact .redKing (ih r w (codeCount b qs 1) n _ legalTail nr rfl nw nt)
        · have hw : w = false := by cases w <;> simp at nw ⊢
          have hz : codeCount b qs 2 = 0 := by simp [hw] at nw; exact nw
          rw [hw]
          exact .white (by simpa [h] using legalHead) (ih r true k n _ legalTail nr nk hz nt)
        · rw [← nt]
          exact .king (ih r w k (codeCount b qs 3) _ legalTail nr nk nw rfl)

theorem lookup_for_two_man_board (rows : Rows) (p : Position) (rk wk : Nat)
    (legal : ∀ q, q ∈ sqs → validPieceAt (p.board.get q) q = true)
    (nr : codeCount p.board sqs 0 = 1) (nk : codeCount p.board sqs 1 = rk)
    (nw : codeCount p.board sqs 2 = 1) (nt : codeCount p.board sqs 3 = wk)
    (covered : twoManCoverage rows sqs false false rk wk 1 = true) :
    rows.contains (encode p) = true := by
  let k := sqs.foldl (extend p.board) 1
  have h := seed_layout_of_board p.board sqs false false rk wk 1 legal nr nk nw nt
  have both := two_man_coverage_complete rows h covered
  have hp : 1 < k := prefix_lt_of_occupied p.board sqs 1 (by decide) (by simp [seed_count_sum,nr,nk,nw,nt]; omega)
  change bothTurns rows k = true at both
  have hn : k ≠ 1 := by omega
  simp [bothTurns, hn, Bool.and_eq_true] at both
  cases turn : p.turn
  · have hc : (Side.red == Side.white) = false := rfl
    simpa [encode, turn, hc, k, extend] using both.1
  · have hc : (Side.white == Side.white) = true := rfl
    simpa [encode, turn, hc, k, extend] using both.2

def loadTwoMan (data : ByteArray) : Except String (Nat × Rows) := do
  let rk := read32 data 4
  unless data.size ≥ 8 && read32 data 0 == 0x374b4843 && rk ≤ 3 do
    throw "invalid CHK7 seed header"
  let (_,_,rows) ← parse ((data.set! 3 50).set! 4 5)
  return (rk,rows)

def inTwoMan (rk wk : Nat) (p : Position) : Bool :=
  pieceCount p.board == 5 &&
    countOf p.board (.piece .red .man) == 1 &&
    countOf p.board (.piece .white .man) == 1 &&
    countOf p.board (.piece .red .king) == rk &&
    countOf p.board (.piece .white .king) == wk &&
    sqs.all (fun q => validPieceAt (p.board.get q) q)

def seedExpected : Nat := 2*(28*28-24)*(30*29*28/6)

def signatureExpected (rk : Nat) : Nat := seedExpected * (if rk == 1 || rk == 2 then 3 else 1)

/-- The row checker operates on memoized moves and ratings. The
obligation is the same as `checkAt`, with no trusted generator output. -/
def checkKnown (term : Option Value) (cur : Entry) (following : List Entry) : Bool :=
  match term with
  | some v => decide (cur.outcome = v)
  | none =>
    match cur.outcome with
    | .win => following.any (fun v => decide (v.outcome = .loss ∧ v.rank < cur.rank))
    | .loss => following.all (fun v => decide (v.outcome = .win ∧ v.rank < cur.rank))
    | .draw => (following.any fun v => decide (v.outcome = .draw)) &&
        (following.all fun v => decide (v.outcome ≠ .loss))

theorem checkKnown_eq_checkAt (lookup : Position → Entry) (p : Position) :
    checkKnown (terminal p) (lookup p) ((children p).map lookup) =
      checkAt arena ⟨fun p => (lookup p).outcome, fun p => (lookup p).rank⟩ p := by
  cases h : terminal p <;> cases h' : (lookup p).outcome <;>
    simp [checkKnown,checkAt,arena,h,h',List.any_map,List.all_map,Function.comp_def]

/-- A terminal result using an already enumerated list of children. -/
def terminalWith (p : Position) (succ : List Position) : Option Value :=
  if !has p.board p.turn then some .loss else
  if !has p.board p.turn.other then some .win else
  if succ.isEmpty then some .loss else none

theorem terminalWith_correct (p : Position) :
    terminalWith p (children p) = terminal p := rfl

def scanTwoMan (rk : Nat) (four red white seed : Rows) : Except String (Nat × Nat × Nat × Nat × Nat) := do
  let wk := 3-rk
  unless rk ≤ 3 && seed.size == signatureExpected rk do throw "wrong CHK7 seed size"
  unless twoManCoverage seed sqs false false rk wk 1 do throw "CHK7 seed coverage failure"
  let lookup := fun k =>
    if k < 2^36 then four.get? k else
      (seed.get? k).orElse fun _ => (red.get? k).orElse fun _ => white.get? k
  let mut edges := 0
  let mut low := 0
  let mut promoteRed := 0
  let mut promoteWhite := 0
  for (key, v) in seed do
    let some p := decode key | throw s!"invalid CHK7 key {key}"
    unless inTwoMan rk wk p do throw s!"out-of-slice CHK7 key {key}"
    let succ := children p
    let term := terminalWith p succ
    let keys := succ.map encode
    let mut ratings : Array Entry := #[]
    for sk in keys do
      let some child := lookup sk | throw s!"missing dependency {sk} for {key}"
      ratings := ratings.push child
    let distinct := keys.eraseDups
    for sk in distinct do
      if sk < 2^36 then low := low+1
      else if red.contains sk then promoteWhite := promoteWhite+1
      else if white.contains sk then promoteRed := promoteRed+1
    unless checkKnown term v ratings.toList do throw s!"invalid CHK7 W/L/D proof at {key}: {repr v}"
    if term.isSome && v.rank != 0 then throw s!"nonzero CHK7 terminal rank at {key}"
    edges := edges+distinct.length
  return (seed.size,edges,low,promoteRed,promoteWhite)

#print axioms two_man_coverage_complete
#print axioms lookup_for_two_man_board

end ClassicGames.Checkers.Wire
