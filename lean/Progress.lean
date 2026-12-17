import Potential
import History

namespace ClassicGames.Checkers

theorem direction_nonzero {s k dr dc} (h : (dr,dc) ∈ dirs s k) : dr ≠ 0 := by
  cases s <;> cases k <;> simp [dirs] at h <;> omega

theorem jumpTarget_facts {b s k q m d} (h : (m,d) ∈ jumpTargets b s k q) :
    ∃ dr dc : Int, (dr,dc) ∈ dirs s k ∧
      offset q dr dc = some m ∧ offset q (2*dr) (2*dc) = some d ∧
      enemy b s m = true ∧ vacancy b d = true := by
  unfold jumpTargets at h
  obtain ⟨⟨dr,dc⟩, dir, test⟩ := List.mem_filterMap.mp h
  cases hm : offset q dr dc with
  | none => simp [hm] at test
  | some mm =>
    cases hd : offset q (2*dr) (2*dc) with
    | none => simp [hm,hd] at test
    | some dd =>
      simp [hm,hd] at test
      obtain ⟨⟨hE,hV⟩,rfl,rfl⟩ := test
      exact ⟨dr,dc,dir,hm,hd,hE,hV⟩

theorem vacancy_get {b d} (h : vacancy b d = true) : b.get d = .empty := by
  unfold vacancy at h
  cases hc : b.get d with
  | empty => rfl
  | piece s k => rw [hc] at h; change false = true at h; contradiction

theorem enemy_get {b s q} (h : enemy b s q = true) :
    ∃ k : Kind, b.get q = .piece s.other k := by
  unfold enemy at h
  cases hc : b.get q with
  | empty => simp [hc] at h
  | piece p k =>
    rw [hc] at h
    cases p <;> cases s <;>
      first | exact ⟨k,rfl⟩ | (change false = true at h; contradiction)

theorem jump_drops {b s k q m d} (hq : b.get q = .piece s k)
    (h : (m,d) ∈ jumpTargets b s k q) :
    potential (put (put (put b q .empty) m .empty) d (.piece s (landingKind s k d))) <
      potential b := by
  obtain ⟨dr,dc,dir,hm,hd,hEnemy,hVac⟩ := jumpTarget_facts h
  obtain ⟨victim,hb⟩ := enemy_get hEnemy
  have hd' := vacancy_get hVac
  have hne : q ≠ m := by
    intro eq
    subst m
    have hrow := offset_row hm
    have hn := direction_nonzero dir
    omega
  have hp := capture_difference b q m d s s.other k (landingKind s k d) victim hne hq hb hd'
  have hw := weight_landing_le s k q d dr dc 2 (by decide) dir (by simpa using hd)
  have hv := weight_piece_pos s.other victim m
  omega

theorem tail_behavior (s : Side) (k : Kind) (n : Nat) (b : Board) (q : Square)
    (hq : b.get q = .piece s k) (t : Tail) (ht : t ∈ captureTails s k n b q) :
    (t.captures = [] → t.endBoard = b) ∧
    (t.captures ≠ [] → potential t.endBoard < potential b) := by
  induction n generalizing b q t with
  | zero =>
    by_cases h : (jumpTargets b s k q).isEmpty
    · simp [captureTails,h] at ht
      subst t
      simp
    · simp [captureTails,h] at ht
  | succ n ih =>
    by_cases h : (jumpTargets b s k q).isEmpty
    · simp [captureTails,h] at ht
      subst t
      simp
    · simp only [captureTails,h,if_false] at ht
      obtain ⟨⟨m,d⟩, hmd, ht⟩ := List.mem_flatMap.mp ht
      let k' := landingKind s k d
      let b' := put (put (put b q .empty) m .empty) d (.piece s k')
      have hd : b'.get d = .piece s k' := by simp [b', get_put]
      have drop : potential b' < potential b := jump_drops hq hmd
      change t ∈ (if (k == .man && k' == .king) then [⟨b',[d],[m]⟩]
        else (captureTails s k n b' d).map fun u => ⟨u.endBoard,d::u.landings,m::u.captures⟩) at ht
      by_cases crown : (k == .man && k' == .king)
      · simp [crown] at ht
        subst t
        simpa using drop
      · simp only [crown,if_false] at ht
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
        have hk : landingKind s k d = k := by
          cases k with
          | king => rfl
          | man =>
            cases hc : isCrown s d with
            | false => simp [landingKind, hc]
            | true =>
              have hh : landingKind s .man d = .king := by
                have hEq : (Kind.man == Kind.man) = true := rfl
                simp [landingKind, hc, hEq]
              exact False.elim (crown (by change (Kind.man == Kind.man && landingKind s .man d == Kind.king) = true; rw [hh]; rfl))
        have hd0 : b'.get d = .piece s k := hd.trans (congrArg (Cell.piece s) hk)
        have H := ih b' d hd0 u hu
        refine ⟨by simp, fun _ => ?_⟩
        by_cases hcaps : u.captures = []
        · rwa [H.1 hcaps]
        · exact Nat.lt_trans (H.2 hcaps) drop

def progresses (p : Position) (m : Move) : Bool :=
  !m.captures.isEmpty || match p.board.get m.origin with
    | .piece _ .man => true
    | _ => false

def historyMoves : History.BoardMoves Position :=
  fun p => (moves p).map fun m => (m.next, progresses p m)

theorem captureMoves_facts {p : Position} {m : Move} (h : m ∈ captureMoves p) :
    progresses p m = true ∧ potential m.next.board < potential p.board := by
  unfold captureMoves at h
  obtain ⟨q, _, hm⟩ := List.mem_flatMap.mp h
  cases hq : p.board.get q with
  | empty => simp [hq] at hm
  | piece s k =>
    by_cases hs : (s == p.turn)
    · simp only [hq,hs,if_pos] at hm
      obtain ⟨t,ht,hm⟩ := List.mem_filterMap.mp hm
      cases he : t.captures with
      | nil => simp [he] at hm
      | cons hd tl =>
        simp [he] at hm
        subst m
        exact ⟨by simp [progresses,he], (tail_behavior s k _ p.board q hq t ht).2 (by simp [he])⟩
    · simp [hq,hs] at hm

theorem quietMoves_facts {p : Position} {m : Move} (h : m ∈ quietMoves p) :
    (progresses p m = true → potential m.next.board < potential p.board) ∧
    (progresses p m = false → potential m.next.board = potential p.board) := by
  unfold quietMoves at h
  obtain ⟨q, _, hm⟩ := List.mem_flatMap.mp h
  cases hq : p.board.get q with
  | empty => simp [hq] at hm
  | piece s k =>
    by_cases hs : (s == p.turn)
    · simp only [hq,hs,if_pos] at hm
      obtain ⟨⟨dr,dc⟩, hdir, hm⟩ := List.mem_filterMap.mp hm
      cases he : offset q dr dc with
      | none => simp [he] at hm
      | some d =>
        simp [he] at hm
        obtain ⟨hd,hm⟩ := hm
        subst m
        have hbal := quiet_difference p.board q d s k (landingKind s k d) hq (vacancy_get hd)
        cases k with
        | man =>
          have hless := weight_landing_man_lt s q d dr dc 1 (by decide) hdir (by simpa using he)
          constructor
          · intro _
            dsimp
            omega
          · simp [progresses,hq]
        | king =>
          constructor
          · simp [progresses,hq]
          · intro _
            dsimp
            have he : landingKind s .king d = .king := rfl
            rw [he] at hbal ⊢
            simp [weight] at hbal
            omega
    · simp [hq,hs] at hm

theorem moves_facts {p : Position} {m : Move} (h : m ∈ moves p) :
    (progresses p m = true → potential m.next.board < potential p.board) ∧
    (progresses p m = false → potential m.next.board = potential p.board) := by
  by_cases hc : (captureMoves p).isEmpty
  · apply quietMoves_facts
    simpa [moves,hc] using h
  · have hh : m ∈ captureMoves p := by simpa [moves,hc] using h
    obtain ⟨hp, hlt⟩ := captureMoves_facts hh
    simp [hp,hlt]

#print axioms jump_drops
#print axioms tail_behavior
end ClassicGames.Checkers
