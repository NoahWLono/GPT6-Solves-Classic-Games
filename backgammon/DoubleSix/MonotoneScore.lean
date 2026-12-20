import DoubleSix.Twin
import DoubleSix.ScoreFloor

/-! Adjacent scores. If the first player needs n rather than n+1, a
previously legal offer disappears only at the already sufficient stake n.
On taking that extra offer in the worse game, its stake is sufficient too.
Its losses are at least as large and only its opponent owns an offer. -/
namespace DoubleSix.Contest
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena
open DoubleSix.Coordinate DoubleSix.Series DoubleSix.Boundary

variable {k n m z i j : ℕ}

def Earlier (k z : ℕ) := ∀ n m, 0 < m → n+m < z → F k (n+1) m ≤ F k n m

theorem Earlier.lower (h : Earlier k z) (hm : 0 < m) (le : i ≤ j)
    (sum : j+m ≤ z) : F k j m ≤ F k i m := by
  induction j,le using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (h j m hm (by omega)).trans (ih (by omega))

theorem Earlier.higher (h : Earlier k z) (hk : 0 < k) (hn : 0 < n) (le : i ≤ j)
    (sum : n+j ≤ z) : F k n i ≤ F k n j := by
  by_cases a : i=0
  · rw [a,F,if_neg hn.ne',if_pos rfl]
    exact (baseline hk n j).1
  linarith only [h.lower hn le (by omega : j+n ≤ z),flip k hn (show 0 < i by omega),
    flip k hn (show 0 < j by omega)]

theorem Earlier.win (h : Earlier k (n+m)) (hm : 0 < m) (hj : 0 < j) :
    F k (n+1-j) m ≤ F k (n-j) m :=
  h.lower hm (by omega) (by omega)

theorem Earlier.loss (h : Earlier k (n+m)) (hk : 0 < k) (hn : 0 < n)
    (hi : 0 < i) (ij : i ≤ j) :
    F k (n+1) (m-j) ≤ F k n (m-i) := by
  by_cases a : m-j=0
  · rw [a,F,if_neg (Nat.succ_ne_zero _),if_pos rfl]
    exact (baseline hk _ _).1
  exact (h n (m-j) (by omega) (by omega)).trans
    (h.higher hk hn (by omega) (by omega))

def Spare (n : ℕ) (c d : Capped k) : Prop := c=d ∨
  ((decode c).owner = some true ∧ (decode d).owner = some false ∧
    Cube.stake (decode c) = 2*n ∧ Cube.stake (decode d) = n)

theorem stake_pos (d : Capped k) : 0 < Cube.stake (decode d) :=
  Nat.pow_pos (by decide)

theorem right_owner {d : Capped k} (own : (decode d).owner = none ∨
    (decode d).owner = some false) (size : 1 < Cube.stake (decode d)) :
    (decode d).owner = some false := by
  rcases own with a|a
  · cases d
    · simp [decode,Cube.center,Cube.stake] at size
    cases a
  exact a

theorem Earlier.twin (h : Earlier k (n+m)) (hk : 0 < k) (hn : 1 < n) (hm : 1 < m) :
    Twin (stage k (n+1) m) (stage k n m) (Spare n) probability probability := by
  have next : 1 < n+1 := by omega
  constructor
  · constructor
    · exact fun _ => ⟨rfl,rfl⟩
    · intro c d cd p l
      change probability.eval (prizes k (n+1) m p
        (Cube.stake (decode c) * Cube.factor l false (decode c))) ≤
        probability.eval (prizes k n m p
        (Cube.stake (decode d) * Cube.factor l false (decode d)))
      rw [award_points,award_points l d]
      let f := Cube.factor l false Cube.center
      have pf : 1 ≤ f := (terminal l).1
      have pc := Nat.mul_pos (stake_pos c) pf
      have pd := Nat.mul_pos (stake_pos d) pf
      cases p
      · rw [gains k next hm pc,gains k hn hm pd]
        rcases cd with e|⟨_,_,sc,sd⟩
        · subst c
          exact h.win (by omega) pd
        change F k (n+1-Cube.stake (decode c)*f) m ≤ F k (n-Cube.stake (decode d)*f) m
        have a := Nat.le_mul_of_pos_right (2*n) pf
        have b := Nat.le_mul_of_pos_right n pf
        rw [sc,sd,Nat.sub_eq_zero_of_le (show n+1 ≤ 2*n*f by omega),
          Nat.sub_eq_zero_of_le b]
      rw [loses k next hm pc,loses k hn hm pd]
      refine h.loss hk (by omega) pd (Nat.mul_le_mul_right f ?_)
      rcases cd with e|⟨_,_,sc,sd⟩
      · rw [e]
      omega
    intro c d cd opt
    change (stage k (n+1) m).canOffer false c = true at opt
    have o := (match_offer _ _ _ _).mp opt
    rcases cd with e|⟨a,_,_,_⟩
    · subst c
      have less : Cube.stake (decode d) < n+1 := (o.2.2 _ rfl).2
      by_cases ok : Cube.stake (decode d) < n
      · refine Or.inr ⟨?_,?_,Or.inl rfl⟩
        · change (stage k n m).canOffer false d = true
          apply (match_offer _ _ _ _).mpr
          refine ⟨o.1,o.2.1,?_⟩
          intro z eq
          cases eq
          exact ⟨noCrawford hn hm,ok⟩
        change probability.eval (prizes k (n+1) m false (Cube.stake (decode d))) ≤
          probability.eval (prizes k n m false (Cube.stake (decode d)))
        rw [gains k next hm (stake_pos d),gains k hn hm (stake_pos d)]
        exact h.win (by omega) (stake_pos d)
      have e : Cube.stake (decode d) = n := by omega
      have own := right_owner o.1 (e.symm ▸ hn)
      left
      right
      change (decode (accept false d)).owner = some true ∧ _ ∧
        Cube.stake (decode (accept false d)) = 2*n ∧ _
      rw [accept_spec _ _ (o.2.1 k rfl)]
      exact ⟨rfl,own,(Cube.take_valid _ _).2.1.trans (congrArg (2*·) e),e⟩
    have own := o.1
    simp [a] at own
  intro c d cd opt
  have o := (match_offer _ _ _ _).mp opt
  rcases cd with e|⟨_,a,_,_⟩
  · subst c
    refine ⟨(match_offer _ _ _ _).mpr ⟨o.1,o.2.1,?_⟩,?_,Or.inl rfl⟩
    · intro z eq
      cases eq
      exact ⟨noCrawford next hm,(o.2.2 _ rfl).2⟩
    change probability.eval (prizes k (n+1) m true (Cube.stake (decode d))) ≤
      probability.eval (prizes k n m true (Cube.stake (decode d)))
    rw [loses k next hm (stake_pos d),loses k hn hm (stake_pos d)]
    exact h.loss hk (by omega) (stake_pos d) le_rfl
  exact False.elim (old_owner opt a)

theorem crawford_mono (hk : 0 < k) (hn : 0 < n) : F k (n+1) 1 ≤ F k n 1 := by
  let R := fun (c d : Capped k) => c = none ∧ d = none
  have h : Twin (stage k (n+1) 1) (stage k n 1) R probability probability := by
    constructor
    · constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · rintro c d ⟨rfl,rfl⟩ p l
        change probability.eval (settle (fresh k) (score (n+1) false) p (points none l)) ≤
          probability.eval (settle (fresh k) (score n false) p (points none l))
        rw [award _ _ _ _ (pts none l).1,award _ _ _ _ (pts none l).1]
        cases p
        · exact (sequence hk).decreases (Nat.sub_le_sub_right (Nat.le_succ n) _)
        exact le_rfl
      rintro c d ⟨rfl,_⟩ opt
      change (stage k (n+1) 1).canOffer false none = true at opt
      rw [disabled] at opt
      contradiction
    rintro c d ⟨_,rfl⟩ opt
    rw [disabled] at opt
    contradiction
  have g := h.opening (i:=0) (j:=0) le_rfl ⟨rfl,rfl⟩
  rwa [price k (Nat.succ_pos _) Nat.one_pos,price k hn Nat.one_pos] at g

theorem adjacent (hk : 0 < k) (n : ℕ) (hm : 0 < m) : F k (n+1) m ≤ F k n m := by
  suffices h : ∀ z, Earlier k z from h (n+m+1) n m hm (by omega)
  intro z
  induction z with
  | zero => intro a b _ hz; omega
  | succ z rec =>
    intro i j hj smaller
    by_cases p : i+j < z
    · exact rec i j hj p
    obtain rfl : z=i+j := by omega
    by_cases a : i=0
    · subst i
      rw [show F k 0 j = 1 by simp [F]]
      exact (edge hk hj).2
    by_cases b : i=1
    · subst i
      have q := (crawford_le hk hj).trans
        ((baseline hk j 2).2 (by decide))
      linarith only [q,flip k Nat.one_pos hj,flip k (by decide : 0 < 2) hj]
    by_cases c : j=1
    · subst j
      exact crawford_mono hk (by omega)
    have g := (rec.twin hk (by omega) (by omega)).opening
      (i:=0) (j:=0) le_rfl (Or.inl rfl)
    rw [price k (Nat.succ_pos _) hj,price k (by omega : 0 < i) hj] at g
    exact g

theorem lower (hk : 0 < k) (hm : 0 < m) (le : i ≤ j) :
    F k j m ≤ F k i m :=
  Earlier.lower (k:=k) (z:=j+m) (fun n _ h _ => adjacent hk n h) hm le le_rfl

theorem higher (hk : 0 < k) (hn : 0 < n) (le : i ≤ j) :
    F k n i ≤ F k n j :=
  Earlier.higher (k:=k) (z:=n+j) (fun a _ h _ => adjacent hk a h) hk hn le le_rfl

theorem ahead (hk : 0 < k) (hn : 0 < n) (le : n ≤ m) : 1/2 ≤ F k n m := by
  linarith only [higher hk hn le,flip k hn hn]

#print axioms Earlier.twin
#print axioms adjacent
#print axioms ahead
end DoubleSix.Contest
