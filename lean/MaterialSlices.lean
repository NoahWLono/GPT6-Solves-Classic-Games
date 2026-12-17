import RuleSpec

namespace ClassicGames.Checkers

def man (_ : Square) : Cell → Nat
  | .piece _ .man => 1
  | _ => 0

def men (b : Board) : Nat := (sqs.map fun q => man q (b.get q)).sum

theorem men_put (b : Board) (q : Square) (x : Cell) :
    men (put b q x) + man q (b.get q) = men b + man q x :=
  sum_put_mem man b q x sqs sqsDistinct (sqsComplete q)

theorem occupancy_quiet (b : Board) (q d : Square) (s : Side) (k : Kind)
    (hq : b.get q = .piece s k) (hd : b.get d = .empty) :
    material (put (put b q .empty) d (.piece s (landingKind s k d))) = material b := by
  have h1 := material_put b q .empty
  have h2 := material_put (put b q .empty) d (.piece s (landingKind s k d))
  have hd' : (put b q .empty).get d = .empty := by simp [get_put,hd]
  rw [hq] at h1
  rw [hd'] at h2
  simp only [occupied,Nat.add_zero] at h1 h2
  omega

/-- A capture reduces the material count by exactly the number of captured
    pieces, even when a multi-jump ends with promotion. -/
theorem sequence_material (s : Side) (k : Kind) {b : Board} {q : Square} {t : Tail}
    (spec : CaptureSeq s k b q t) (hq : b.get q = .piece s k) :
    material t.endBoard + t.captures.length = material b := by
  induction spec with
  | stop => simp
  | @crown b q m d hmd _ =>
    exact jump_material b s k q m d hq hmd
  | @advance b q m d t hmd hc _ ih =>
    have h1 := jump_material b s k q m d hq hmd
    have h2 := ih (jumped_has_piece b s k q m d hc)
    simp only [List.length_cons]
    omega

theorem quiet_men_eq_or_drop (b : Board) (q d : Square) (s : Side) (k : Kind)
    (hq : b.get q = .piece s k) (hd : b.get d = .empty) :
    men (put (put b q .empty) d (.piece s (landingKind s k d))) ≤ men b := by
  have h1 := men_put b q .empty
  have h2 := men_put (put b q .empty) d (.piece s (landingKind s k d))
  have hd' : (put b q .empty).get d = .empty := by simp [get_put,hd]
  rw [hq] at h1
  rw [hd'] at h2
  simp only [man,Nat.add_zero] at h1 h2
  have hk : man d (.piece s (landingKind s k d)) ≤ man q (.piece s k) := by
    cases k with
    | king => exact Nat.le_refl _
    | man => cases landingKind s .man d <;> simp [man]
  change _ ≤ _
  change men (put (put b q .empty) d (.piece s (landingKind s k d))) =
      men (put b q .empty) + man d (.piece s (landingKind s k d)) at h2
  change men (put b q .empty) + man q (.piece s k) = men b at h1
  omega

/-- Move dependencies descend by material count or, at equal count, stay
    within or descend by count of uncrowned pieces. This permits ordered
    cross-slice replay: no piece can be uncrowned by a future move. -/
theorem ordered_material_transition {p : Position} {m : Move} (h : m ∈ moves p) :
    material m.next.board < material p.board ∨
    (material m.next.board = material p.board ∧ men m.next.board ≤ men p.board) := by
  rcases moves_correct.mp h with hc | ⟨_,hq⟩
  · obtain ⟨q,k,t,ho,hseq,hne,rfl⟩ := hc
    have hh := sequence_material p.turn k hseq ho
    have hn : 0 < t.captures.length := by cases h : t.captures <;> simp_all
    left
    exact by change material t.endBoard < material p.board; omega
  · obtain ⟨q,k,d,dr,dc,ho,_,_,hd,rfl⟩ := hq
    right
    exact ⟨occupancy_quiet p.board q d p.turn k ho hd,quiet_men_eq_or_drop p.board q d p.turn k ho hd⟩

#print axioms ordered_material_transition
end ClassicGames.Checkers
