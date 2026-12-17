import Wire

namespace ClassicGames.Checkers.Wire

/-- The language of canonical packed layouts. Starting with sentinel 1 and
    the increasing playable-square list, each square is either empty or
    holds one permitted piece. The remaining budget counts occupied squares. -/
inductive Layout : List Square → Nat → Nat → Nat → Prop where
  | done {n p} : Layout [] n p p
  | budget {q qs p} : Layout (q::qs) 0 p p
  | skip {q qs n p k} : Layout qs (n+1) p k → Layout (q::qs) (n+1) p k
  | place {q qs n p k c} :
      c < 4 → validPieceAt (cellOf c) q = true →
      Layout qs n (128*p + 4*q.val + c) k →
      Layout (q::qs) (n+1) p k

def bothTurns (rows : Rows) (k : Nat) : Bool :=
  if k == 1 then true else rows.contains (2*k) && rows.contains (2*k+1)

def pieceCodes : List Nat := [0,1,2,3]

/-- Stream through the full layout grammar without materializing 14 million
    vectors, using the independent table lookup for both turns at each leaf. -/
def coverage (rows : Rows) : List Square → Nat → Nat → Bool
  | [],_,p => bothTurns rows p
  | _::_,0,p => bothTurns rows p
  | q::qs,n+1,p =>
    coverage rows qs (n+1) p &&
      pieceCodes.all (fun c =>
        if validPieceAt (cellOf c) q then coverage rows qs n (128*p+4*q.val+c) else true)

def kingCoverage (rows : Rows) : List Square → Nat → Nat → Bool
  | [],_,p => bothTurns rows p
  | _::_,0,p => bothTurns rows p
  | q::qs,n+1,p =>
    kingCoverage rows qs (n+1) p &&
    kingCoverage rows qs n (128*p+4*q.val+1) &&
    kingCoverage rows qs n (128*p+4*q.val+3)

theorem code_mem (c : Nat) (h : c < 4) : c ∈ pieceCodes := by
  have hc : c=0 ∨ c=1 ∨ c=2 ∨ c=3 := by omega
  rcases hc with rfl|rfl|rfl|rfl <;> decide

theorem coverage_complete (rows : Rows) {qs : List Square} {n p k : Nat}
    (hl : Layout qs n p k) (ok : coverage rows qs n p = true) :
    bothTurns rows k = true := by
  induction hl with
  | done => exact ok
  | budget => exact ok
  | skip _ ih =>
    simp only [coverage,Bool.and_eq_true] at ok
    exact ih ok.1
  | @place q qs n p k c hc hc' _ ih =>
    simp only [coverage,Bool.and_eq_true] at ok
    have h := List.all_eq_true.mp ok.2 c (code_mem c hc)
    exact ih (by simpa only [hc',if_true] using h)

theorem lookup_for_each_generated (rows : Rows) (bound k : Nat)
    (layout : Layout sqs bound 1 k) (nonempty : k ≠ 1)
    (allKeys : coverage rows sqs bound 1 = true) :
    rows.contains (2*k) = true ∧ rows.contains (2*k+1) = true := by
  have h := coverage_complete rows layout allKeys
  have hk : (k == 1) = false := by simpa using nonempty
  simpa [bothTurns,hk] using h

def occupiedIn (b : Board) (qs : List Square) : Nat :=
  (qs.filter fun q => (codeOf (b.get q)).isSome).length

def extend (b : Board) (p : Nat) (q : Square) : Nat :=
  match codeOf (b.get q) with
  | none => p
  | some c => 128*p + 4*q.val + c

theorem codeFacts {cell : Cell} {c : Nat} (h : codeOf cell = some c) :
    c < 4 ∧ cellOf c = cell := by
  cases cell with
  | empty => simp [codeOf] at h
  | piece side kind =>
    cases side <;> cases kind <;> simp [codeOf] at h <;> subst c <;> decide

theorem empty_fold (b : Board) (qs : List Square) (p : Nat) (hn : occupiedIn b qs = 0) :
    qs.foldl (extend b) p = p := by
  induction qs generalizing p with
  | nil => first | rfl | exact Nat.le_refl _
  | cons q qs ih =>
    cases hc : codeOf (b.get q) with
    | none =>
      simp only [occupiedIn, List.filter_cons, hc, Option.isSome_none, if_false, Bool.false_eq_true] at hn
      simpa only [List.foldl_cons,extend,hc] using ih p hn
    | some c => simp [occupiedIn,hc] at hn

theorem layout_of_board (b : Board) (qs : List Square) (n p : Nat)
    (legal : ∀ q, q ∈ qs → validPieceAt (b.get q) q = true)
    (budget : occupiedIn b qs ≤ n) :
    Layout qs n p (qs.foldl (extend b) p) := by
  induction qs generalizing n p with
  | nil => exact .done
  | cons q qs ih =>
    cases n with
    | zero =>
      have hz : occupiedIn b (q::qs) = 0 := Nat.eq_zero_of_le_zero budget
      rw [empty_fold b (q::qs) p hz]
      exact .budget
    | succ n =>
      have htail : ∀ u, u ∈ qs → validPieceAt (b.get u) u = true :=
        fun u h => legal u (List.mem_cons_of_mem _ h)
      have hhead := legal q (by simp)
      cases hc : codeOf (b.get q) with
      | none =>
        have hb : occupiedIn b qs ≤ n+1 := by simpa [occupiedIn,hc] using budget
        simp only [List.foldl_cons,extend,hc]
        exact .skip (ih (n+1) p htail hb)
      | some c =>
        have hcount : occupiedIn b qs + 1 ≤ n+1 := by
          simpa [occupiedIn,hc] using budget
        have hb := Nat.le_of_succ_le_succ hcount
        obtain ⟨hr,he⟩ := codeFacts hc
        simp only [List.foldl_cons,extend,hc]
        exact .place hr (by simpa [he] using hhead)
          (ih n (128*p + 4*q.val + c) htail hb)

theorem prefix_le (b : Board) (qs : List Square) (p : Nat) :
    p ≤ qs.foldl (extend b) p := by
  induction qs generalizing p with
  | nil => first | rfl | exact Nat.le_refl _
  | cons q qs ih =>
    change p ≤ qs.foldl (extend b) (extend b p q)
    have h := ih (extend b p q)
    have he : p ≤ extend b p q := by
      unfold extend
      split <;> omega
    exact Nat.le_trans he h

theorem prefix_lt_of_occupied (b : Board) (qs : List Square) (p : Nat)
    (hp : 0 < p) (h : 0 < occupiedIn b qs) :
    p < qs.foldl (extend b) p := by
  induction qs generalizing p with
  | nil => simp [occupiedIn] at h
  | cons q qs ih =>
    cases hc : codeOf (b.get q) with
    | none =>
      have h' : 0 < occupiedIn b qs := by simpa [occupiedIn,hc] using h
      simpa [extend,hc] using ih p hp h'
    | some c =>
      have hw : p < 128*p + 4*q.val + c := by omega
      have hf := prefix_le b qs (128*p + 4*q.val + c)
      simpa [extend,hc] using Nat.lt_of_lt_of_le hw hf

/-- The actual coverage traversal finds the wire label for every nonempty
    bounded board specified in terms of its playable-square contents. -/
theorem lookup_for_board (rows : Rows) (bound : Nat) (p : Position)
    (pieceLegal : ∀ q, q ∈ sqs → validPieceAt (p.board.get q) q = true)
    (positive : 0 < occupiedIn p.board sqs)
    (within : occupiedIn p.board sqs ≤ bound)
    (ok : coverage rows sqs bound 1 = true) :
    rows.contains (encode p) = true := by
  let k := sqs.foldl (extend p.board) 1
  have hL : Layout sqs bound 1 k := layout_of_board p.board sqs bound 1 pieceLegal within
  have hp : 1 < k := prefix_lt_of_occupied p.board sqs 1 (by decide) positive
  obtain ⟨hr,hw⟩ := lookup_for_each_generated rows bound k hL (by omega) ok
  cases turn : p.turn
  · have hColor : (Side.red == Side.white) = false := rfl
    simpa [encode,turn,hColor,k,extend] using hr
  · have hColor : (Side.white == Side.white) = true := rfl
    simpa [encode,turn,hColor,k,extend] using hw

inductive KingLayout : List Square → Nat → Nat → Nat → Prop where
  | done {n p} : KingLayout [] n p p
  | budget {q qs p} : KingLayout (q::qs) 0 p p
  | skip {q qs n p k} : KingLayout qs (n+1) p k → KingLayout (q::qs) (n+1) p k
  | red {q qs n p k} :
      KingLayout qs n (128*p + 4*q.val + 1) k → KingLayout (q::qs) (n+1) p k
  | white {q qs n p k} :
      KingLayout qs n (128*p + 4*q.val + 3) k → KingLayout (q::qs) (n+1) p k

theorem king_coverage_complete (rows : Rows) {qs : List Square} {n p k : Nat}
    (hl : KingLayout qs n p k) (ok : kingCoverage rows qs n p = true) :
    bothTurns rows k = true := by
  induction hl with
  | done => exact ok
  | budget => exact ok
  | skip _ ih =>
    simp only [kingCoverage,Bool.and_eq_true] at ok
    exact ih ok.1.1
  | red _ ih =>
    simp only [kingCoverage,Bool.and_eq_true] at ok
    exact ih ok.1.2
  | white _ ih =>
    simp only [kingCoverage,Bool.and_eq_true] at ok
    exact ih ok.2

theorem king_layout_of_board (b : Board) (qs : List Square) (n p : Nat)
    (legal : ∀ q, q ∈ qs → codeOf (b.get q) = none ∨
      codeOf (b.get q) = some 1 ∨ codeOf (b.get q) = some 3)
    (budget : occupiedIn b qs ≤ n) :
    KingLayout qs n p (qs.foldl (extend b) p) := by
  induction qs generalizing n p with
  | nil => exact .done
  | cons q qs ih =>
    cases n with
    | zero =>
      have hz : occupiedIn b (q::qs) = 0 := Nat.eq_zero_of_le_zero budget
      rw [empty_fold b (q::qs) p hz]
      exact .budget
    | succ n =>
      have htail : ∀ u, u ∈ qs → codeOf (b.get u) = none ∨
          codeOf (b.get u) = some 1 ∨ codeOf (b.get u) = some 3 :=
        fun u h => legal u (List.mem_cons_of_mem _ h)
      rcases legal q (by simp) with hc | hc | hc
      · have hb : occupiedIn b qs ≤ n+1 := by simpa [occupiedIn,hc] using budget
        simp only [List.foldl_cons,extend,hc]
        exact .skip (ih (n+1) p htail hb)
      · have hb : occupiedIn b qs ≤ n := Nat.le_of_succ_le_succ
          (by simpa [occupiedIn,hc] using budget)
        simp only [List.foldl_cons,extend,hc]
        exact .red (ih n _ htail hb)
      · have hb : occupiedIn b qs ≤ n := Nat.le_of_succ_le_succ
          (by simpa [occupiedIn,hc] using budget)
        simp only [List.foldl_cons,extend,hc]
        exact .white (ih n _ htail hb)

theorem lookup_for_king_board (rows : Rows) (bound : Nat) (p : Position)
    (pieceLegal : ∀ q, q ∈ sqs → codeOf (p.board.get q) = none ∨
      codeOf (p.board.get q) = some 1 ∨ codeOf (p.board.get q) = some 3)
    (positive : 0 < occupiedIn p.board sqs)
    (within : occupiedIn p.board sqs ≤ bound)
    (ok : kingCoverage rows sqs bound 1 = true) :
    rows.contains (encode p) = true := by
  let k := sqs.foldl (extend p.board) 1
  have hL : KingLayout sqs bound 1 k := king_layout_of_board p.board sqs bound 1 pieceLegal within
  have hp : 1 < k := prefix_lt_of_occupied p.board sqs 1 (by decide) positive
  have hb := king_coverage_complete rows hL ok
  have hk : (k == 1) = false := by
    have hne : k ≠ 1 := by omega
    simpa using hne
  have ht : rows.contains (2*k) = true ∧ rows.contains (2*k+1) = true := by
    simpa [bothTurns,hk] using hb
  cases turn : p.turn
  · have hColor : (Side.red == Side.white) = false := rfl
    simpa [encode,turn,hColor,k,extend] using ht.1
  · have hColor : (Side.white == Side.white) = true := rfl
    simpa [encode,turn,hColor,k,extend] using ht.2

#print axioms lookup_for_king_board
#print axioms lookup_for_board
#print axioms lookup_for_each_generated
end ClassicGames.Checkers.Wire
