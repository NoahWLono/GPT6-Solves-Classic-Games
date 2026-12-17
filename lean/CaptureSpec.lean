import Progress

namespace ClassicGames.Checkers

def occupied (_ : Square) : Cell → Nat
  | .empty => 0
  | .piece .. => 1

def material (b : Board) : Nat := (sqs.map fun q => occupied q (b.get q)).sum

theorem material_le_squares (b : Board) : material b ≤ 32 := by
  have aux : ∀ xs : List Square, (xs.map fun q => occupied q (b.get q)).sum ≤ xs.length := by
    intro xs
    induction xs with
    | nil => simp
    | cons q qs ih =>
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      have hq : occupied q (b.get q) ≤ 1 := by cases b.get q <;> simp [occupied]
      omega
  have h := aux sqs
  unfold sqs at h
  simp only [List.length_finRange] at h
  exact h

theorem material_put (b : Board) (q : Square) (x : Cell) :
    material (put b q x) + occupied q (b.get q) = material b + occupied q x :=
  sum_put_mem occupied b q x sqs sqsDistinct (sqsComplete q)

def jumped (b : Board) (s : Side) (k : Kind) (q m d : Square) : Board :=
  put (put (put b q .empty) m .empty) d (.piece s (landingKind s k d))

def crownsNow (s : Side) (k : Kind) (d : Square) : Bool :=
  (k == .man) && (landingKind s k d == .king)

theorem jumped_has_piece (b : Board) (s : Side) (k : Kind) (q m d : Square)
    (hc : crownsNow s k d = false) :
    (jumped b s k q m d).get d = .piece s k := by
  have hk : landingKind s k d = k := by
    cases k with
    | king => rfl
    | man =>
      cases he : isCrown s d with
      | false => simp [landingKind,he]
      | true =>
        have hEq : (Kind.man == Kind.man) = true := rfl
        have hh : landingKind s .man d = .king := by simp [landingKind,he,hEq]
        simp [crownsNow,hh,hEq,show (Kind.king == Kind.king) = true from rfl] at hc
  simp [jumped,get_put,hk]

theorem jump_material (b : Board) (s : Side) (k : Kind) (q m d : Square)
    (hq : b.get q = .piece s k) (h : (m,d) ∈ jumpTargets b s k q) :
    material (jumped b s k q m d) + 1 = material b := by
  obtain ⟨dr,dc,dir,hm,_,hEnemy,hVac⟩ := jumpTarget_facts h
  obtain ⟨victim,hb⟩ := enemy_get hEnemy
  have hd := vacancy_get hVac
  have hne : q ≠ m := by
    intro eq
    subst m
    have hrow := offset_row hm
    have hn := direction_nonzero dir
    omega
  have h1 := material_put b q .empty
  have h2 := material_put (put b q .empty) m .empty
  have h3 := material_put (put (put b q .empty) m .empty) d (.piece s (landingKind s k d))
  have he : (put (put b q .empty) m .empty).get d = .empty := by simp [get_put,hd]
  rw [hq] at h1
  rw [get_put,if_neg hne,hb] at h2
  rw [he] at h3
  simp only [occupied, Nat.add_zero] at h1 h2 h3
  unfold jumped
  omega

/-- Unbounded inductive specification of a whole capture sequence; the only
    bound is that of the finite game board, not a search-depth convention. -/
inductive CaptureSeq (s : Side) (k : Kind) : Board → Square → Tail → Prop where
  | stop {b q} : jumpTargets b s k q = [] → CaptureSeq s k b q ⟨b,[],[]⟩
  | crown {b q m d} :
      (m,d) ∈ jumpTargets b s k q → crownsNow s k d = true →
      CaptureSeq s k b q ⟨jumped b s k q m d,[d],[m]⟩
  | advance {b q m d t} :
      (m,d) ∈ jumpTargets b s k q → crownsNow s k d = false →
      CaptureSeq s k (jumped b s k q m d) d t →
      CaptureSeq s k b q ⟨t.endBoard,d::t.landings,m::t.captures⟩

/-- Any reported jump line is finite, complete, forward where required,
    and stops immediately on crowning, according to the inductive spec. -/
theorem tail_sound (s : Side) (k : Kind) (fuel : Nat) (b : Board) (q : Square) (t : Tail)
    (h : t ∈ captureTails s k fuel b q) : CaptureSeq s k b q t := by
  induction fuel generalizing b q t with
  | zero =>
    by_cases he : jumpTargets b s k q = []
    · simp [captureTails,he] at h
      subst t
      exact .stop he
    · simp [captureTails,he] at h
  | succ n ih =>
    by_cases he : jumpTargets b s k q = []
    · simp [captureTails,he] at h
      subst t
      exact .stop he
    · have hE : (jumpTargets b s k q).isEmpty = false := by
        cases hs : jumpTargets b s k q <;> simp_all
      simp only [captureTails,hE,if_false] at h
      obtain ⟨⟨m,d⟩, hmd, ht⟩ := List.mem_flatMap.mp h
      cases hc : crownsNow s k d with
      | true =>
        change t ∈ (if crownsNow s k d then [⟨jumped b s k q m d,[d],[m]⟩] else _) at ht
        simp only [hc,if_true,List.mem_singleton] at ht
        subst t
        exact .crown hmd hc
      | false =>
        change t ∈ (if crownsNow s k d then _ else
          (captureTails s k n (jumped b s k q m d) d).map fun u =>
            ⟨u.endBoard,d::u.landings,m::u.captures⟩) at ht
        simp only [hc,if_false] at ht
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
        exact .advance hmd hc (ih _ _ _ hu)

theorem jumpNonempty {b s k q m d} (h : (m,d) ∈ jumpTargets b s k q) :
    (jumpTargets b s k q).isEmpty = false := by
  cases he : jumpTargets b s k q <;> simp_all

theorem tail_complete (s : Side) (k : Kind) {b : Board} {q : Square} {t : Tail}
    (spec : CaptureSeq s k b q t) (hq : b.get q = .piece s k) (fuel : Nat)
    (enough : material b ≤ fuel) : t ∈ captureTails s k fuel b q := by
  induction spec generalizing fuel with
  | stop he =>
    cases fuel <;> simp [captureTails, he]
  | @crown b q m d hmd hc =>
    have hdrop := jump_material b s k q m d hq hmd
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [captureTails, jumpNonempty hmd, if_false]
      apply List.mem_flatMap.mpr
      refine ⟨(m,d),hmd,?_⟩
      change (Tail.mk (jumped b s k q m d) [d] [m]) ∈
        (if crownsNow s k d then [Tail.mk (jumped b s k q m d) [d] [m]]
         else (captureTails s k n (jumped b s k q m d) d).map fun u =>
           Tail.mk u.endBoard (d::u.landings) (m::u.captures))
      simp [hc]
  | @advance b q m d t hmd hc _ ih =>
    have hdrop := jump_material b s k q m d hq hmd
    cases fuel with
    | zero => omega
    | succ n =>
      simp only [captureTails, jumpNonempty hmd, if_false]
      apply List.mem_flatMap.mpr
      refine ⟨(m,d),hmd,?_⟩
      change (Tail.mk t.endBoard (d::t.landings) (m::t.captures)) ∈
        (if crownsNow s k d then [Tail.mk (jumped b s k q m d) [d] [m]]
         else (captureTails s k n (jumped b s k q m d) d).map fun u =>
           Tail.mk u.endBoard (d::u.landings) (m::u.captures))
      simp only [hc,if_false]
      exact List.mem_map.mpr ⟨t, ih (jumped_has_piece b s k q m d hc) n (by omega), rfl⟩

theorem no_capture_truncation (s : Side) (k : Kind) (b : Board) (q : Square)
    (hq : b.get q = .piece s k) (t : Tail) :
    t ∈ captureTails s k 32 b q ↔ CaptureSeq s k b q t :=
  ⟨tail_sound s k 32 b q t, fun spec => tail_complete s k spec hq 32 (material_le_squares b)⟩

#print axioms no_capture_truncation
#print axioms jump_material
#print axioms tail_sound
end ClassicGames.Checkers
