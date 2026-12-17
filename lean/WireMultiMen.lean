import WireSameMen

namespace ClassicGames.Checkers.Wire
open Retrograde

def materialCost (r w k n : Nat) : Nat := r+w+k+n

/-- Packed layouts with both colours of man and an exact count of each king. -/
inductive MaterialLayout : List Square → Nat → Nat → Nat → Nat → Nat → Nat → Prop where
  | done {qs p} : MaterialLayout qs 0 0 0 0 p p
  | skip {q qs r w k n p key} : 0 < materialCost r w k n →
      MaterialLayout qs r w k n p key → MaterialLayout (q::qs) r w k n p key
  | red {q qs r w k n p key} : validPieceAt (.piece .red .man) q = true →
      MaterialLayout qs r w k n (128*p+4*q.val) key → MaterialLayout (q::qs) (r+1) w k n p key
  | white {q qs r w k n p key} : validPieceAt (.piece .white .man) q = true →
      MaterialLayout qs r w k n (128*p+4*q.val+2) key → MaterialLayout (q::qs) r (w+1) k n p key
  | redKing {q qs r w k n p key} :
      MaterialLayout qs r w k n (128*p+4*q.val+1) key → MaterialLayout (q::qs) r w (k+1) n p key
  | king {q qs r w k n p key} :
      MaterialLayout qs r w k n (128*p+4*q.val+3) key → MaterialLayout (q::qs) r w k (n+1) p key

def materialCoverage (rows : Rows) : List Square → Nat → Nat → Nat → Nat → Nat → Bool
  | [], r, w, k, n, p => if materialCost r w k n == 0 then bothTurns rows p else true
  | q::qs, r, w, k, n, p =>
    if materialCost r w k n > qs.length+1 then true else
    if materialCost r w k n == 0 then bothTurns rows p else
      materialCoverage rows qs r w k n p &&
      (if r == 0 || !validPieceAt (.piece .red .man) q then true
        else materialCoverage rows qs (r-1) w k n (128*p+4*q.val)) &&
      (if w == 0 || !validPieceAt (.piece .white .man) q then true
        else materialCoverage rows qs r (w-1) k n (128*p+4*q.val+2)) &&
      (if k == 0 then true else materialCoverage rows qs r w (k-1) n (128*p+4*q.val+1)) &&
      (if n == 0 then true else materialCoverage rows qs r w k (n-1) (128*p+4*q.val+3))

theorem material_fits {qs r w k n p key} (h : MaterialLayout qs r w k n p key) :
    materialCost r w k n ≤ qs.length := by
  induction h <;> simp [materialCost] at * <;> omega

theorem material_coverage_complete (rows : Rows) {qs r w k n p key}
    (h : MaterialLayout qs r w k n p key)
    (ok : materialCoverage rows qs r w k n p = true) : bothTurns rows key = true := by
  have fits := material_fits h
  induction h with
  | @done qs p => cases qs <;> simpa [materialCoverage,materialCost] using ok
  | @skip q qs r w k n p key pos sub ih =>
    have nd : materialCost r w k n ≠ 0 := by omega
    simp only [List.length_cons] at fits
    simp [materialCoverage, Nat.not_lt.mpr fits, nd, Bool.and_eq_true] at ok
    exact ih ok.1.1.1.1 (material_fits sub)
  | @red q qs r w k n p key legal sub ih =>
    simp only [List.length_cons] at fits
    have nd : materialCost (r+1) w k n ≠ 0 := by unfold materialCost; omega
    simp [materialCoverage, Nat.not_lt.mpr fits, nd, legal, Bool.and_eq_true] at ok
    exact ih ok.1.1.1.2 (material_fits sub)
  | @white q qs r w k n p key legal sub ih =>
    simp only [List.length_cons] at fits
    have nd : materialCost r (w+1) k n ≠ 0 := by unfold materialCost; omega
    simp [materialCoverage, Nat.not_lt.mpr fits, nd, legal, Bool.and_eq_true] at ok
    exact ih ok.1.1.2 (material_fits sub)
  | @redKing q qs r w k n p key sub ih =>
    simp only [List.length_cons] at fits
    have nd : materialCost r w (k+1) n ≠ 0 := by unfold materialCost; omega
    simp [materialCoverage, Nat.not_lt.mpr fits, nd, Bool.and_eq_true] at ok
    exact ih ok.1.2 (material_fits sub)
  | @king q qs r w k n p key sub ih =>
    simp only [List.length_cons] at fits
    have nd : materialCost r w k (n+1) ≠ 0 := by unfold materialCost; omega
    simp [materialCoverage, Nat.not_lt.mpr fits, nd, Bool.and_eq_true] at ok
    exact ih ok.2 (material_fits sub)

theorem material_layout_of_board (b : Board) (qs : List Square) (r w k n p : Nat)
    (legal : ∀ q, q ∈ qs → validPieceAt (b.get q) q = true)
    (nr : codeCount b qs 0 = r)
    (nk : codeCount b qs 1 = k)
    (nw : codeCount b qs 2 = w)
    (nt : codeCount b qs 3 = n) :
    MaterialLayout qs r w k n p (qs.foldl (extend b) p) := by
  induction qs generalizing r w k n p with
  | nil =>
    simp [codeCount] at nr nk nw nt
    subst r; subst w; subst k; subst n
    exact .done
  | cons q qs ih =>
    by_cases z : materialCost r w k n = 0
    · unfold materialCost at z
      have hr : r = 0 := by omega
      have hw : w = 0 := by omega
      have hk : k = 0 := by omega
      have hn : n = 0 := by omega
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
        · rw [← nr]
          exact .red (by simpa [h] using legalHead) (ih (codeCount b qs 0) w k n _ legalTail rfl nk nw nt)
        · rw [← nk]
          exact .redKing (ih r w (codeCount b qs 1) n _ legalTail nr rfl nw nt)
        · rw [← nw]
          exact .white (by simpa [h] using legalHead) (ih r (codeCount b qs 2) k n _ legalTail nr nk rfl nt)
        · rw [← nt]
          exact .king (ih r w k (codeCount b qs 3) _ legalTail nr nk nw rfl)

theorem lookup_for_material_board (rows : Rows) (p : Position) (rm wm rk wk : Nat)
    (legal : ∀ q, q ∈ sqs → validPieceAt (p.board.get q) q = true)
    (nr : codeCount p.board sqs 0 = rm) (nk : codeCount p.board sqs 1 = rk)
    (nw : codeCount p.board sqs 2 = wm) (nt : codeCount p.board sqs 3 = wk)
    (nonempty : 0 < materialCost rm wm rk wk)
    (covered : materialCoverage rows sqs rm wm rk wk 1 = true) :
    rows.contains (encode p) = true := by
  let k := sqs.foldl (extend p.board) 1
  have h := material_layout_of_board p.board sqs rm wm rk wk 1 legal nr nk nw nt
  have both := material_coverage_complete rows h covered
  have hp : 1 < k := prefix_lt_of_occupied p.board sqs 1 (by decide) (by rw [seed_count_sum,nr,nk,nw,nt]; unfold materialCost at nonempty; omega)
  change bothTurns rows k = true at both
  have hn : k ≠ 1 := by omega
  simp [bothTurns, hn, Bool.and_eq_true] at both
  cases turn : p.turn
  · have hc : (Side.red == Side.white) = false := rfl
    simpa [encode, turn, hc, k, extend] using both.1
  · have hc : (Side.white == Side.white) = true := rfl
    simpa [encode, turn, hc, k, extend] using both.2


structure MaterialMode where
  rm : Nat
  rk : Nat
  wm : Nat
  wk : Nat
  deriving BEq, DecidableEq

def loadMulti (data : ByteArray) : Except String (MaterialMode × Rows) := do
  let n := read32 data 4
  let rm := n/512
  let rk := (n/64)%8
  let wm := (n/8)%8
  let wk := n%8
  unless data.size ≥ 8 && read32 data 0 == 0x394b4843 && n < 4096 &&
      0 < rm && 0 < wm && 3 ≤ rm+wm && rm+rk+wm+wk == 5 do
    throw "invalid CHK9 signature"
  let (_,_,rows) ← parse (((((data.set! 3 50).set! 4 5).set! 5 0).set! 6 0).set! 7 0)
  return (⟨rm,rk,wm,wk⟩,rows)

def loadPromotion (data : ByteArray) : Except String (MaterialMode × Rows) := do
  match read32 data 0 with
  | 0x374b4843 =>
    let (rk,rows) ← loadTwoMan data
    return (⟨1,rk,1,3-rk⟩,rows)
  | 0x384b4843 =>
    let (mode,rows) ← loadSame data
    return (if mode.side == .red then ⟨mode.men,mode.own,0,5-mode.men-mode.own⟩
      else ⟨0,5-mode.men-mode.own,mode.men,mode.own⟩,rows)
  | _ => loadMulti data

def redPromote (m : MaterialMode) : MaterialMode := ⟨m.rm-1,m.rk+1,m.wm,m.wk⟩
def whitePromote (m : MaterialMode) : MaterialMode := ⟨m.rm,m.rk,m.wm-1,m.wk+1⟩

def multiExpected (m : MaterialMode) : Nat :=
  let pairs := ((List.range (m.rm+1)).map fun i =>
    choose 24 i * choose 4 (m.rm-i) * choose (28-i) m.wm).sum
  2*pairs*choose (32-m.rm-m.wm) (m.rk+m.wk)*choose (m.rk+m.wk) m.rk

def scanMulti (m : MaterialMode) (four red white rows : Rows) :
    Except String (Nat × Nat × Nat × Nat × Nat) := do
  unless rows.size == multiExpected m do throw "wrong CHK9 row count"
  unless materialCoverage rows sqs m.rm m.wm m.rk m.wk 1 do throw "CHK9 coverage failure"
  let lookup := fun k =>
    if k < 2^36 then four.get? k else
      (rows.get? k).orElse fun _ => (red.get? k).orElse fun _ => white.get? k
  let mut edges := 0
  let mut captures := 0
  let mut rp := 0
  let mut wp := 0
  for (key,v) in rows do
    let some p := decode key | throw s!"invalid CHK9 key {key}"
    unless countOf p.board (.piece .red .man) == m.rm &&
        countOf p.board (.piece .white .man) == m.wm &&
        countOf p.board (.piece .red .king) == m.rk &&
        countOf p.board (.piece .white .king) == m.wk &&
        sqs.all (fun q => validPieceAt (p.board.get q) q) do throw s!"out-of-signature CHK9 key {key}"
    let succ := children p
    let term := terminalWith p succ
    let keys := succ.map encode
    let mut ratings : Array Entry := #[]
    for k in keys do
      let some e := lookup k | throw s!"missing CHK9 dependency {k}"
      ratings := ratings.push e
    let distinct := keys.eraseDups
    for k in distinct do
      if k < 2^36 then captures := captures+1
      else if red.contains k then rp := rp+1
      else if white.contains k then wp := wp+1
    unless checkKnown term v ratings.toList do throw s!"invalid CHK9 W/L/D proof at {key}"
    if term.isSome && v.rank != 0 then throw s!"wrong CHK9 terminal rank at {key}"
    edges := edges+distinct.length
  return (rows.size,edges,captures,rp,wp)

#print axioms material_coverage_complete
#print axioms lookup_for_material_board
end ClassicGames.Checkers.Wire
