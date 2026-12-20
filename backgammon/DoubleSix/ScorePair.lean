import DoubleSix.MonotoneScore

/-! A comparison of a match against the same game at interchanged
scores. At the two openings one side or the other is favoured. Inside
the game each possible terminal award is paired with its reflection.
Equal cube histories suffice, even on a fifty-point redouble chain. -/
namespace DoubleSix.Contest
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena
open DoubleSix.Coordinate DoubleSix.Series DoubleSix.Boundary

variable {k n m j : ℕ} {z : ℝ}

theorem flip_zero (k : ℕ) (hn : 0 < n) (m : ℕ) :
    F k n m + F k m n = 1 := by
  by_cases h : m=0
  · subst m
    simp [F,hn.ne']
  exact flip k hn (by omega)

noncomputable def credit (z : ℝ) : Coordinate.Units :=
  ⟨probability.a,probability.b+z-1,probability.pos⟩

theorem credit_eval (z x : ℝ) :
    (credit z).eval x = probability.eval x + z - 1 := by
  simp only [credit,Units.eval]
  ring

theorem pair_prizes (hn : 1 < n) (hm : 1 < m) (hj : 0 < j)
    (g : z ≤ F k (n-j) m + F k n (m-j)) (p : Bool) :
    (credit z).eval (prizes k m n p j) ≤ probability.eval (prizes k n m p j) := by
  rw [credit_eval]
  cases p
  · rw [gains k hm hn hj,gains k hn hm hj]
    linarith only [g,flip_zero k (show 0 < n by omega) (m-j)]
  rw [loses k hm hn hj,loses k hn hm hj]
  linarith only [g,flip_zero k (show 0 < m by omega) (n-j)]

def Prize (j : ℕ) := ∃ a f : ℕ, 1 ≤ f ∧ f ≤ 3 ∧ j = 2^a * f

theorem unit_prize (c : Capped k) : Prize (Cube.stake (decode c)) :=
  ⟨_,1,le_rfl,by decide,(mul_one _).symm⟩

theorem mirror (hm : 1 < m) (order : m ≤ n)
    (pairs : ∀ j : ℕ, 0 < j → Prize j → z ≤ F k (n-j) m + F k n (m-j)) :
    z ≤ 2 * F k n m := by
  have hn : 1 < n := by omega
  have both {j : ℕ} := pair_prizes (k:=k) (j:=j) (z:=z) hn hm
  have h : Twin (stage k m n) (stage k n m) Eq (credit z) probability := by
    constructor
    · constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · rintro c d rfl p l
        change (credit z).eval (prizes k m n p
            (Cube.stake (decode c) * Cube.factor l false (decode c))) ≤
          probability.eval (prizes k n m p
            (Cube.stake (decode c) * Cube.factor l false (decode c)))
        rw [award_points]
        have pf := terminal l
        have pos := Nat.mul_pos (stake_pos c) pf.1
        exact both pos (pairs _ pos ⟨_,_,pf.1,pf.2,rfl⟩) p
      rintro c d rfl opt
      change (stage k m n).canOffer false c = true at opt
      have o := (match_offer _ _ _ _).mp opt
      refine Or.inr ⟨?_,?_,rfl⟩
      · change (stage k n m).canOffer false c = true
        apply (match_offer _ _ _ _).mpr
        refine ⟨o.1,o.2.1,?_⟩
        intro v e
        cases e
        exact ⟨noCrawford hn hm,lt_of_lt_of_le ((o.2.2 _ rfl).2) order⟩
      exact both (stake_pos c) (pairs _ (stake_pos c) (unit_prize c)) false
    rintro c d rfl opt
    have o := (match_offer _ _ _ _).mp opt
    refine ⟨(match_offer _ _ _ _).mpr ⟨o.1,o.2.1,?_⟩,?_,rfl⟩
    · intro v e
      cases e
      exact ⟨noCrawford hm hn,lt_of_lt_of_le ((o.2.2 _ rfl).2) order⟩
    exact both (stake_pos c) (pairs _ (stake_pos c) (unit_prize c)) true
  have ini : (credit z).eval 0 ≤ probability.eval (2*z) := by
    rw [credit_eval,chance,chance]; linarith
  have g := h.opening ini rfl
  rw [credit_eval,price k (by omega : 0 < m) (by omega : 0 < n),
      price k (by omega : 0 < n) (by omega : 0 < m)] at g
  linarith only [g,flip k (show 0 < n by omega) (show 0 < m by omega)]

#print axioms mirror
end DoubleSix.Contest
