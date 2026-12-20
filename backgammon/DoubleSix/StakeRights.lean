import DoubleSix.StakeTurns

/-! Cube ownership and the two kinds of paired positions. -/
namespace DoubleSix.Stakes
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Boundary
open DoubleSix.Contest DoubleSix.Coordinate DoubleSix.Transport

variable {k n m s r : ℕ} {c d : Capped k} {x y z t : ℝ} {u : Vect k}

abbrev held (c : Capped k) (p : Bool) := (decode c).owner = some p

structure Along (s : ℕ) (c d : Capped k) (x y : ℝ) : Prop where
  left : st c = s
  right : st d = s
  mirror : c = Exchange.flip d
  kind : (c=none ∧ d=none ∧ s=1 ∧ x=y) ∨ (held c true ∧ held d false)

theorem Along.center (x : ℝ) : Along 1 (none : Capped k) none x x :=
  ⟨rfl,rfl,rfl,Or.inl ⟨rfl,rfl,rfl,rfl⟩⟩

theorem Along.holder (link : Along s c d x y) (large : 1 < s) : held c true := by
  rcases link.kind with ⟨_,_,a,_⟩|⟨a,_⟩
  · omega
  exact a

noncomputable abbrev liveCube (n m : ℕ) (p : Bool) (c : Capped k) :=
  (stage k n m).canOffer p c = true

theorem taken {p : Bool} (off : liveCube n m p c) :
    st (accept p c) = 2*st c ∧ held (accept p c) (!p) := by
  have o := (match_offer _ _ _ _).mp off
  unfold st held
  rw [accept_spec _ _ (o.2.1 k rfl)]
  exact (Cube.take_valid _ _).2

theorem Along.both (link : Along s c d x y) (hn : 1 < n) (hm : 1 < m)
    (ld : s < m) (off : liveCube n m false d) : liveCube n m true c := by
  have a := (match_offer _ _ _ _).mp off
  apply (match_offer _ _ _ _).mpr
  refine ⟨?_,?_,?_⟩
  · rcases link.kind with ⟨e,_⟩|⟨e,_⟩
    · subst c; exact Or.inl rfl
    exact Or.inr e
  · rw [link.mirror,Exchange.exponent]
    exact a.2.1
  intro w e
  cases e
  exact ⟨noCrawford hn hm,lt_of_eq_of_lt link.left ld⟩

theorem Along.paid {v : ℝ} (link : Along s c d x y)
    (a : liveCube n m true c) (b : liveCube n m false d) :
    Along (2*s) (accept false d) (accept true c) t v := by
  obtain ⟨p,pc⟩ := taken a
  obtain ⟨q,qd⟩ := taken b
  refine ⟨q.trans (congrArg (2*·) link.right),p.trans (congrArg (2*·) link.left),?_,
    Or.inr ⟨qd,pc⟩⟩
  rw [Exchange.accept_flip,link.mirror,Exchange.flip_twice,Bool.not_true]

noncomputable def advance (n m : ℕ) (u : Vect k) := T _ (game (stage k n m)) u

theorem leave (n m : ℕ) (u : Vect k) (b : Position) (c : Capped k) :
    probability.eval (advance n m u (b,true,c)) ≤ rollsNow n m u b true c := by
  apply probability.mono
  rw [advance,formula]
  split
  · exact min_le_left _ _
  exact le_rfl

theorem fixed (n m : ℕ) (u : Vect k) (b : Position) (p : Bool) (c : Capped k)
    (no : ¬liveCube n m p c) :
    probability.eval (advance n m u (b,p,c)) = rollsNow n m u b p c := by
  rw [advance,formula,if_neg no]
  rfl

theorem frozen (n m : ℕ) (u : Vect k) (b : Position) (p : Bool) (c : Capped k)
    (h : held c true) :
    probability.eval (advance n m u (b,p,c)) ≤ rollsNow n m u b p c := by
  cases p
  · apply le_of_eq
    apply fixed
    intro off
    have a := ((match_offer _ _ _ _).mp off).1
    simp [show (decode c).owner = some true from h] at a
  exact leave _ _ _ _ _

theorem max_formula (hn : 1 < n) (hm : 1 < m) (u : Vect k) (b : Position)
    (e : liveCube n m false d) (sd : st d = s) :
    probability.eval (advance n m u (b,false,d)) =
    max (rollsNow n m u b false d) (min (wins k n m s) (rollsNow n m u b false (accept false d))) := by
  have price : probability.eval ((stage k n m).pass false d) = wins k n m s := by
    change probability.eval (prizes k n m false (st d)) = _
    unfold st at sd
    rw [gains k hn hm (stake_pos d),sd]
    rfl
  rw [advance,formula,if_pos e,if_neg Bool.false_ne_true,probability.high,probability.low,price]
  rfl

theorem min_formula (hn : 1 < n) (hm : 1 < m) (u : Vect k) (b : Position)
    (e : liveCube n m true c) (sc : st c = s) :
    probability.eval (advance n m u (b,true,c)) =
    min (rollsNow n m u b true c)
      (max (losses k n m s) (rollsNow n m u b true (accept true c))) := by
  have price : probability.eval ((stage k n m).pass true c) = losses k n m s := by
    change probability.eval (prizes k n m true (st c)) = _
    unfold st at sc
    rw [loses k hn hm (stake_pos c),sc]
    rfl
  rw [advance,formula,if_pos e,if_pos rfl,probability.low,probability.high,price]
  rfl

theorem Range.sufficient (p : Range (wins k n m) (fun _ => 0) s (2*s) x y z)
    (hn : 1 < n) (ld : m ≤ s) : Range (wins k n m) (losses k n m) s (2*s) x y z := by
  refine ⟨p.left,p.right,p.bound,?_⟩
  intro f lo hi
  have a := Nat.le_mul_of_pos_right s lo
  have b := Nat.le_mul_of_pos_right (2*s) lo
  have zero : F k n 0 = 0 := by simp [F,show n≠0 by omega]
  rw [losses,losses,Nat.sub_eq_zero_of_le (show m ≤ 2*s*f by omega),
      Nat.sub_eq_zero_of_le (show m ≤ s*f by omega),zero]
  exact p.points f lo hi

#print axioms Along.paid
end DoubleSix.Stakes
