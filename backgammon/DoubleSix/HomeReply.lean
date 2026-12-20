import DoubleSix.HomeRows

/-! Interpret the two kinds of prices at a checker child. -/
namespace DoubleSix.Endgame
open DoubleSix.Rules DoubleSix.Rules.Race DoubleSix.Full DoubleSix.Arena DoubleSix.Post
open DoubleSix.Bear (rolls)
namespace Book

variable {w : Book} {e i j k : Nat} {p clip : Bool} {b : Position} {r : Roll}

def flag (pos : 0 < e) (clip : Bool) : Capped e := if clip then none else paid pos

def node (pos : 0 < e) (b : Position) (p clip : Bool) : State (Capped e) :=
  (b,p,flag pos clip)

def ResultAt (w : Book) (pos : 0 < e) (b : Position) (i j : Nat) :=
  (∀ p, matchValue e score (b,p,paid pos) = w.mark p (w.win i j)) ∧
   matchValue e score (b,true,none) = w.mark true (w.lead i j)

theorem complement (p : Bool) (nz : k ≠ 0) (valid : w.known j k) :
    w.mark (!p) (w.win j k) = w.mark p (w.price j k) := by
  rw [price,if_neg nz,mark,mark,Nat.cast_sub valid.2.2]
  push_cast
  cases p <;> simp [sign] <;> ring

theorem truncate (q : Nat) : min 0 (w.mark true q) = w.mark true (max w.h q) := by
  have z : w.mark true w.h = 0 := by simp [mark]
  rw [← z]
  rcases le_total w.h q with l|l
  · rw [max_eq_right l,min_eq_right (compare (w:=w) true l)]
  rw [max_eq_left l,min_eq_left (compare (w:=w) true l)]

theorem leaf (pos : 0 < e) (good : w.Check) (v : At w.toChart b i j)
    (dr : r ∈ rolls) (ok : clip = true → p = true)
    (m : Plays (node pos b p clip) r) (rep : Repr w.toChart m.val.2.1 k)
    (entry : k = 0 ∨ w.known j k)
    (ih : ∀ z : Position, At w.toChart z j k → horizon z.val < horizon b.val →
      k ≠ 0 → w.ResultAt pos z j k) :
    pay _ (matchValue e score)
      (next (gameTerms e) (node pos b p clip) (flag pos clip) r m) =
        w.mark p (w.amount clip j k) := by
  by_cases live : finished m.val.2.swap
  · have hz := (done rep).mp live
    have a := Late.off_turn v.off (tr:=m.val.1) (z:=m.val.2) m.property
    simp only [next,live,dif_pos,pay,Sum.elim_inl,id,node,amount,price,if_pos hz]
    cases clip
    · simpa only [flag,Bool.false_eq_true,if_false,full good] using
        paid_win pos p m.val.2.2
    rw [ok rfl]
    simp only [if_true,max_eq_right (by omega : w.h ≤ 2*w.h),full good,flag,
      centered e true _ a]
    rfl
  obtain ⟨u,d⟩ := shift (s:=node pos b p clip) v dr rep live
  have nz : k ≠ 0 := mt (done rep).mpr live
  have wv := entry.resolve_left nz
  have val := (ih _ u d nz).1 (!p)
  rw [complement p nz wv] at val
  simp only [next,dif_neg live,pay,Sum.elim_inr]
  change matchValue e score (child m live,!p,flag pos clip) = _
  cases clip
  · exact val
  have eq := ok rfl
  subst p
  rw [show (!true) = false from rfl] at val
  rw [flag,if_pos rfl,show (!true) = false from rfl,always_double pos _ u.off,val]
  exact truncate _

#print axioms leaf
end Book
end DoubleSix.Endgame
