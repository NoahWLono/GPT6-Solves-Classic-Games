import WireTwoMan

namespace ClassicGames.Checkers.Wire

open Retrograde

def sameCoverage (rows : Rows) (side : Side) : List Square → Nat → Nat → Nat → Nat → Bool
  | [], m, r, w, acc => if m+r+w == 0 then bothTurns rows acc else true
  | q::qs, m, r, w, acc =>
    if m+r+w > qs.length+1 then true else
    if m+r+w == 0 then bothTurns rows acc else
    sameCoverage rows side qs m r w acc &&
      (if m == 0 || !validPieceAt (.piece side .man) q then true
        else sameCoverage rows side qs (m-1) r w (128*acc+4*q.val+manCode side)) &&
      (if r == 0 then true else sameCoverage rows side qs m (r-1) w (128*acc+4*q.val+1)) &&
      (if w == 0 then true else sameCoverage rows side qs m r (w-1) (128*acc+4*q.val+3))

inductive SameLayout (side : Side) : List Square → Nat → Nat → Nat → Nat → Nat → Prop where
  | done {qs p} : SameLayout side qs 0 0 0 p p
  | skip {q qs m r w p key} : 0 < m+r+w →
      SameLayout side qs m r w p key → SameLayout side (q::qs) m r w p key
  | man {q qs m r w p key} : validPieceAt (.piece side .man) q = true →
      SameLayout side qs m r w (128*p+4*q.val+manCode side) key →
      SameLayout side (q::qs) (m+1) r w p key
  | redKing {q qs m r w p key} :
      SameLayout side qs m r w (128*p+4*q.val+1) key → SameLayout side (q::qs) m (r+1) w p key
  | whiteKing {q qs m r w p key} :
      SameLayout side qs m r w (128*p+4*q.val+3) key → SameLayout side (q::qs) m r (w+1) p key

theorem same_layout_fits {s qs m r w p k} (h : SameLayout s qs m r w p k) :
    m+r+w ≤ qs.length := by
  induction h <;> simp at * <;> omega

theorem same_coverage_complete (rows : Rows) {s qs m r w p k}
    (h : SameLayout s qs m r w p k)
    (ok : sameCoverage rows s qs m r w p = true) : bothTurns rows k = true := by
  have fits := same_layout_fits h
  induction h with
  | @done qs p => cases qs <;> simpa [sameCoverage] using ok
  | @skip q qs m r w p k pos sub ih =>
    simp only [List.length_cons] at fits
    simp [sameCoverage, Nat.not_lt.mpr fits, Nat.ne_of_gt pos, Bool.and_eq_true] at ok
    exact ih ok.1.1.1 (same_layout_fits sub)
  | @man q qs m r w p k legal sub ih =>
    simp only [List.length_cons] at fits
    have hn : m+1+r+w ≠ 0 := by omega
    simp [sameCoverage, Nat.not_lt.mpr fits, hn, legal, Bool.and_eq_true] at ok
    exact ih ok.1.1.2 (same_layout_fits sub)
  | @redKing q qs m r w p k sub ih =>
    simp only [List.length_cons] at fits
    have hn : m+(r+1)+w ≠ 0 := by omega
    simp [sameCoverage, Nat.not_lt.mpr fits, hn, Bool.and_eq_true] at ok
    exact ih ok.1.2 (same_layout_fits sub)
  | @whiteKing q qs m r w p k sub ih =>
    simp only [List.length_cons] at fits
    have hn : m+r+(w+1) ≠ 0 := by omega
    simp [sameCoverage, Nat.not_lt.mpr fits, hn, Bool.and_eq_true] at ok
    exact ih ok.2 (same_layout_fits sub)

@[local simp] theorem rr : (Side.red == Side.red) = true := rfl
@[local simp] theorem rwSide : (Side.red == Side.white) = false := rfl
@[local simp] theorem wrSide : (Side.white == Side.red) = false := rfl
@[local simp] theorem ww : (Side.white == Side.white) = true := rfl

theorem same_layout_of_board (b : Board) (qs : List Square) (s : Side) (m r w p : Nat)
    (legal : ∀ q, q ∈ qs → validPieceAt (b.get q) q = true)
    (hm0 : codeCount b qs 0 = if s == .red then m else 0)
    (hr : codeCount b qs 1 = r)
    (hm2 : codeCount b qs 2 = if s == .white then m else 0)
    (hw : codeCount b qs 3 = w) :
    SameLayout s qs m r w p (qs.foldl (extend b) p) := by
  induction qs generalizing m r w p with
  | nil =>
    cases s <;> simp [codeCount] at hm0 hr hm2 hw
    all_goals subst m; subst r; subst w; exact .done
  | cons q qs ih =>
    by_cases z : m+r+w = 0
    · have hm : m = 0 := by omega
      have h0 : r = 0 := by omega
      have h2 : w = 0 := by omega
      have empty : occupiedIn b (q::qs) = 0 := by
        rw [seed_count_sum,hm0,hr,hm2,hw]
        simp [hm,h0,h2]
      rw [empty_fold b (q::qs) p empty,hm,h0,h2]
      exact .done
    · have tail : ∀ x, x ∈ qs → validPieceAt (b.get x) x = true :=
        fun x hx => legal x (List.mem_cons_of_mem _ hx)
      have head := legal q (by simp)
      cases h : b.get q with
      | empty =>
        simp [codeCount_cons,h,codeOf] at hm0 hr hm2 hw
        simp [extend,h,codeOf]
        exact .skip (Nat.pos_of_ne_zero z) (ih m r w p tail hm0 hr hm2 hw)
      | piece colour kind =>
        cases colour <;> cases kind <;>
          simp [codeCount_cons,h,codeOf] at hm0 hr hm2 hw <;>
          simp [extend,h,codeOf]
        · have col : s = .red := by cases s <;> simp at hm0 ⊢
          subst s
          simp at hm0 hm2
          rw [← hm0]
          exact .man (by simpa [h] using head)
            (by simpa [manCode] using ih (codeCount b qs 0) r w (128*p+4*q.val) tail rfl hr hm2 hw)
        · rw [←hr]
          exact .redKing (ih m (codeCount b qs 1) w _ tail hm0 rfl hm2 hw)
        · have col : s = .white := by cases s <;> simp at hm2 ⊢
          subst s
          simp at hm0 hm2
          rw [←hm2]
          exact .man (by simpa [h] using head)
            (by simpa [manCode] using ih (codeCount b qs 2) r w (128*p+4*q.val+2) tail hm0 hr rfl hw)
        · rw [←hw]
          exact .whiteKing (ih m r (codeCount b qs 3) _ tail hm0 hr hm2 rfl)

theorem lookup_for_same_board (rows : Rows) (p : Position) (side : Side) (m r w : Nat)
    (legal : ∀ q, q ∈ sqs → validPieceAt (p.board.get q) q = true)
    (hm0 : codeCount p.board sqs 0 = if side == .red then m else 0)
    (hr : codeCount p.board sqs 1 = r)
    (hm2 : codeCount p.board sqs 2 = if side == .white then m else 0)
    (hw : codeCount p.board sqs 3 = w) (nonzero : 0 < m+r+w)
    (ok : sameCoverage rows side sqs m r w 1 = true) :
    rows.contains (encode p) = true := by
  let k := sqs.foldl (extend p.board) 1
  have h := same_layout_of_board p.board sqs side m r w 1 legal hm0 hr hm2 hw
  have both := same_coverage_complete rows h ok
  have occ : 0 < occupiedIn p.board sqs := by
    rw [seed_count_sum,hm0,hr,hm2,hw]
    cases side <;> simp <;> omega
  have hp : 1 < k := prefix_lt_of_occupied p.board sqs 1 (by decide) occ
  change bothTurns rows k = true at both
  have hn : k ≠ 1 := by omega
  simp [bothTurns,hn,Bool.and_eq_true] at both
  cases turn : p.turn
  · have hc : (Side.red == Side.white) = false := rfl
    simpa [encode,turn,hc,k,extend] using both.1
  · have hc : (Side.white == Side.white) = true := rfl
    simpa [encode,turn,hc,k,extend] using both.2

structure SameMode where
  men : Nat
  side : Side
  own : Nat

def loadSame (data : ByteArray) : Except String (SameMode × Rows) := do
  let mode := read32 data 4
  let men := mode/8
  let own := mode%4
  unless data.size ≥ 8 && read32 data 0 == 0x384b4843 &&
      2 ≤ men && men ≤ 4 && men+own ≤ 4 do throw "invalid CHK8 signature"
  let (_,_,rows) ← parse ((data.set! 3 50).set! 4 5)
  return (⟨men, if mode%8 ≥ 4 then .white else .red, own⟩,rows)

def choose (n : Nat) : Nat → Nat
  | 0 => 1
  | k+1 => choose n k * (n-k) / (k+1)

def sameExpected (mode : SameMode) : Nat :=
  2 * choose 28 mode.men * choose (32-mode.men) (5-mode.men) * choose (5-mode.men) mode.own

def scanSame (mode : SameMode) (four promotion rows : Rows) :
    Except String (Nat × Nat × Nat × Nat) := do
  let kings := 5-mode.men
  let rk := if mode.side == .red then mode.own else kings-mode.own
  let wk := kings-rk
  unless rows.size == sameExpected mode do throw "wrong CHK8 row count"
  unless sameCoverage rows mode.side sqs mode.men rk wk 1 do throw "CHK8 coverage failure"
  let lookup := fun k =>
    if k < 2^36 then four.get? k else
      (rows.get? k).orElse fun _ => promotion.get? k
  let mut edges := 0
  let mut captures := 0
  let mut promotions := 0
  for (key, v) in rows do
    let some p := decode key | throw s!"invalid CHK8 position key {key}"
    unless pieceCount p.board == 5 && countOf p.board (.piece mode.side .man) == mode.men &&
        countOf p.board (.piece .red .king) == rk && countOf p.board (.piece .white .king) == wk &&
        sqs.all (fun q => validPieceAt (p.board.get q) q) do throw s!"out-of-signature CHK8 key {key}"
    let succ := children p
    let term := terminalWith p succ
    let keys := succ.map encode
    let mut ratings : Array Entry := #[]
    for k in keys do
      let some e := lookup k | throw s!"missing CHK8 dependency {k}"
      ratings := ratings.push e
    let distinct := keys.eraseDups
    for k in distinct do
      if k < 2^36 then captures := captures+1
      else if promotion.contains k then promotions := promotions+1
    unless checkKnown term v ratings.toList do throw s!"invalid CHK8 W/L/D proof at {key}"
    if term.isSome && v.rank != 0 then throw s!"wrong CHK8 terminal rank at {key}"
    edges := edges+distinct.length
  return (rows.size,edges,captures,promotions)

#print axioms same_coverage_complete
#print axioms lookup_for_same_board
end ClassicGames.Checkers.Wire
