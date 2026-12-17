import Board

namespace ClassicGames.Checkers

/-- Remaining forward steps for men, plus one token per piece.
    Crowning sends a man with remaining distance zero to king weight one. -/
def weight (q : Square) : Cell → Nat
  | .empty => 0
  | .piece _ .king => 1
  | .piece .red .man => 1 + (7 - row q)
  | .piece .white .man => 1 + row q

def potential (b : Board) : Nat := (sqs.map fun q => weight q (b.get q)).sum

theorem get_put (b : Board) (q j : Square) (x : Cell) :
    (put b q x).get j = if q = j then x else b.get j := by
  change (b.set q.val x q.isLt)[j.val] = _
  rw [Vector.getElem_set]
  by_cases h : q = j
  · simp [h]
  · have hn : q.val ≠ j.val := fun e => h (Fin.ext e)
    simpa only [h, hn, if_false] using (show b[j.val] = b.get j from rfl)

theorem sum_put_not_mem (score : Square → Cell → Nat) (b : Board) (q : Square) (x : Cell) (xs : List Square)
    (h : q ∉ xs) :
    (xs.map fun j => score j ((put b q x).get j)).sum =
      (xs.map fun j => score j (b.get j)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hm
  have hne : q ≠ j := by
    intro eq
    apply h
    simpa [eq] using hm
  simp [get_put, hne]

theorem sum_put_mem (score : Square → Cell → Nat) (b : Board) (q : Square) (x : Cell) (xs : List Square)
    (hd : xs.Nodup) (h : q ∈ xs) :
    (xs.map fun j => score j ((put b q x).get j)).sum + score q (b.get q) =
      (xs.map fun j => score j (b.get j)).sum + score q x := by
  induction xs with
  | nil => simp at h
  | cons j js ih =>
    obtain ⟨hn, htail⟩ := List.nodup_cons.mp hd
    by_cases e : q = j
    · subst j
      simp only [List.map_cons, List.sum_cons]
      have hq' : (put b q x).get q = x := by simp [get_put]
      rw [hq', sum_put_not_mem score b q x js hn]
      omega
    · have hm : q ∈ js := (List.mem_cons.mp h).resolve_left e
      have ht := ih htail hm
      simp only [List.map_cons,List.sum_cons]
      have hj : (put b q x).get j = b.get j := by simp [get_put,e]
      rw [hj]
      omega

theorem sqsComplete (q : Square) : q ∈ sqs := by
  have h : q.val < sqs.length := by
    change _ < (List.finRange _).length
    rw [List.length_finRange]
    exact q.isLt
  apply List.mem_of_getElem (i := q.val) (h := h)
  apply Fin.ext
  unfold sqs
  rw [List.getElem_finRange]
  rfl

theorem sqsDistinct : sqs.Nodup := by decide +kernel

theorem potential_put (b : Board) (q : Square) (x : Cell) :
    potential (put b q x) + weight q (b.get q) = potential b + weight q x :=
  sum_put_mem weight b q x sqs sqsDistinct (sqsComplete q)

theorem quiet_difference (b : Board) (q d : Square) (side : Side) (k k' : Kind)
    (hq : b.get q = .piece side k) (hd : b.get d = .empty) :
    potential (put (put b q .empty) d (.piece side k')) + weight q (.piece side k) =
      potential b + weight d (.piece side k') := by
  have ha := potential_put b q .empty
  have hb := potential_put (put b q .empty) d (.piece side k')
  have hw : weight d ((put b q .empty).get d) = 0 := by simp [get_put, hd, weight]
  rw [hq, show weight q .empty = 0 from rfl] at ha
  rw [hw] at hb
  omega

theorem capture_difference (b : Board) (q m d : Square) (side opponent : Side)
    (k k' victim : Kind) (distinct : q ≠ m)
    (hq : b.get q = .piece side k) (hm : b.get m = .piece opponent victim)
    (hd : b.get d = .empty) :
    potential (put (put (put b q .empty) m .empty) d (.piece side k')) +
      weight q (.piece side k) + weight m (.piece opponent victim) =
      potential b + weight d (.piece side k') := by
  have ha := potential_put b q .empty
  have hb := potential_put (put b q .empty) m .empty
  have hc := potential_put (put (put b q .empty) m .empty) d (.piece side k')
  have hw : weight d ((put (put b q .empty) m .empty).get d) = 0 := by
    simp [get_put, hd, weight]
  rw [hq, show weight q .empty = 0 from rfl] at ha
  rw [get_put, if_neg distinct, hm, show weight m .empty = 0 from rfl] at hb
  rw [hw] at hc
  omega

theorem row_range (q : Square) : row q < 8 := by
  unfold row
  have h := q.isLt
  omega

theorem offset_row {q d : Square} {dr dc : Int} (h : offset q dr dc = some d) :
    (row d : Int) = (row q : Int) + dr := by
  unfold offset at h
  unfold atSquare at h
  split at h
  next hbound =>
    obtain ⟨hr0, hr8, hc0, hc8, hp⟩ := hbound
    split at h
    next hd =>
      injection h with eq
      subst d
      let r : Int := Int.ofNat (row q) + dr
      let c : Int := Int.ofNat (col q) + dc
      change 0 ≤ r at hr0
      change 0 ≤ c at hc0
      change c < 8 at hc8
      change (↑((4 * r.toNat + c.toNat / 2) / 4) : Int) = r
      have hc' : c.toNat < 8 := by omega
      have he : (4 * r.toNat + c.toNat / 2) / 4 = r.toNat := by omega
      rw [he]
      exact Int.toNat_of_nonneg hr0
    next => contradiction
  next => contradiction

theorem weight_landing_man_lt (s : Side) (q d : Square) (dr dc : Int)
    (n : Nat) (hpos : 0 < n) (hdir : (dr,dc) ∈ dirs s .man)
    (hland : offset q (↑n * dr) (↑n * dc) = some d) :
    weight d (.piece s (landingKind s .man d)) < weight q (.piece s .man) := by
  have hr := offset_row hland
  have hq := row_range q
  have hd := row_range d
  cases s with
  | red =>
      have hdr : dr = 1 := by simp [dirs] at hdir; omega
      simp [hdr] at hr
      have hb : (Side.red == Side.red) = true := rfl
      have hk : (Kind.man == Kind.man) = true := rfl
      by_cases hc : row d = 7 <;> simp [landingKind, isCrown, hb, hk, hc, weight] <;> omega
  | white =>
      have hdr : dr = -1 := by simp [dirs] at hdir; omega
      simp [hdr] at hr
      have hb : (Side.white == Side.red) = false := rfl
      have hk : (Kind.man == Kind.man) = true := rfl
      by_cases hc : row d = 0 <;> simp [landingKind, isCrown, hb, hk, hc, weight] <;> omega

theorem weight_landing_le (s : Side) (k : Kind) (q d : Square) (dr dc : Int)
    (n : Nat) (hpos : 0 < n) (hdir : (dr,dc) ∈ dirs s k)
    (hland : offset q (↑n * dr) (↑n * dc) = some d) :
    weight d (.piece s (landingKind s k d)) ≤ weight q (.piece s k) := by
  cases k with
  | king => simp [landingKind, weight]
  | man => exact Nat.le_of_lt (weight_landing_man_lt s q d dr dc n hpos hdir hland)

theorem weight_piece_pos (s : Side) (k : Kind) (q : Square) :
    0 < weight q (.piece s k) := by cases s <;> cases k <;> simp [weight] <;> omega

#print axioms potential_put
#print axioms capture_difference
end ClassicGames.Checkers
