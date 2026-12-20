import DoubleSix.ScorePair
import DoubleSix.TiltGame

/-! Comparing two match scores at different caps. Reverse both players
so an extra offer in the longer match can be answered with a take.
The extra double then precludes every unmatched offer that could hurt
the comparison. -/
namespace DoubleSix.Contest
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules
open DoubleSix.Coordinate DoubleSix.Boundary DoubleSix.Tilt

structure Shift (k l n m a b : ℕ) (C : ℝ) : Prop where
  large : 0 < l
  first : 1 < n
  second : 1 < m
  addA : n ≤ a
  addB : m ≤ b
  allowA : k=l ∨ n ≤ 2^l
  allowB : k=l ∨ m ≤ 2^k
  pos : 0 ≤ C
  gain : ∀ j, 0 < j → C * F k (n-j) m ≤ F l (a-j) b
  loss : ∀ j, 0 < j → C * F k n (m-j) ≤ F l a (b-j)

variable {k l n m a b i j : ℕ} {C : ℝ}
noncomputable def complementScale (C : ℝ) (h : 0 ≤ C) : Units :=
  ⟨C/2,1-C/2,by positivity⟩

theorem scale_eval (h : 0 ≤ C) (z : ℝ) :
    (complementScale C h).eval z = 1-C+C*probability.eval z := by
  rw [chance]
  unfold complementScale Units.eval
  ring

inductive Frame (m : ℕ) (c : Capped l) (d : Capped k) : Prop
  | same (e : decode c = decode d)
  | more (xc : (decode c).owner = some true) (xd : (decode d).owner = some false)
      (size : amount c = 2*amount d) (ends : m ≤ amount d)

theorem Shift.award (h : Shift k l n m a b C) (p : Bool)
    (positive : 0 < j) (less : j ≤ i) (extra : i=j ∨ m ≤ j) :
    probability.eval (prizes l b a p i) ≤
      (complementScale C h.pos).eval (prizes k m n p j) := by
  have hb := h.second.trans_le h.addB
  have ha := h.first.trans_le h.addA
  have hit := positive.trans_le less
  rw [scale_eval]
  cases p
  · rw [gains l hb ha hit,gains k h.second h.first positive]
    have g : C * F k n (m-j) ≤ F l a (b-i) := by
      rcases extra with rfl|settled
      · exact h.loss _ positive
      rw [Nat.sub_eq_zero_of_le settled,F,if_neg (by have := h.first; omega),if_pos rfl,mul_zero]
      exact (baseline h.large _ _).1
    have f := flip_zero k (show 0 < n by have := h.first; omega) (m-j)
    linarith only [g,flip_zero l (show 0 < a by omega) (b-i),congrArg (C*·) f]
  rw [loses l hb ha hit,loses k h.second h.first positive]
  have g := (h.gain j positive).trans (lower h.large
    (show 0 < b by omega) (Nat.sub_le_sub_left less a))
  have f := flip_zero k (show 0 < m by have := h.second; omega) (n-j)
  linarith only [g,flip_zero l (show 0 < b by omega) (a-i),congrArg (C*·) f]

theorem Shift.comparison (h : Shift k l n m a b C) :
    Twin (stage l b a) (stage k m n) (Frame m) probability (complementScale C h.pos) := by
  have hb := h.second.trans_le h.addB
  have ha := h.first.trans_le h.addA
  constructor
  · constructor
    · exact fun _ => ⟨rfl,rfl⟩
    · intro c d f p side
      change probability.eval (prizes l b a p
        (Cube.stake (decode c)*Cube.factor side false (decode c))) ≤
        (complementScale C h.pos).eval (prizes k m n p (Cube.stake (decode d)*Cube.factor side false (decode d)))
      rw [award_points side c,award_points side d]
      have sf := (terminal side).1
      have pd := Nat.mul_pos (stake_pos d) sf
      cases f with
      | same eq =>
        rw [eq]
        exact h.award _ pd le_rfl (Or.inl rfl)
      | more _ _ size done =>
        exact h.award _ pd (Nat.mul_le_mul_right _ (show amount d ≤ amount c by omega))
          (Or.inr (done.trans (Nat.le_mul_of_pos_right _ sf)))
    intro c d f off
    change (stage l b a).canOffer false c = true at off
    obtain ⟨hc,own,_⟩ := (match_live l hb ha _ _).mp off
    cases f with
    | more x _ _ _ => simp [owns,x] at own
    | same e =>
      have eq : amount c=amount d := congrArg Cube.stake e
      rw [owns,e] at own
      by_cases y : amount d < m
      · have hd : (decode d).exponent < k := by
          rcases h.allowB with rfl|p
          · rwa [← e]
          exact from_price (y.trans_le p)
        refine Or.inr ⟨(match_live k h.second h.first _ _).mpr ⟨hd,own,y⟩,
          h.award _ (stake_pos d) eq.ge (Or.inl eq), Frame.same (taken hc hd e)⟩
      exact Or.inl (Frame.more (tick hc).2
        (right_owner own (show 1 < amount d by have := h.second; omega))
        ((tick hc).1.trans (congrArg (2*·) eq)) (le_of_not_gt y))
  intro c d f off
  obtain ⟨hd,own,room⟩ := (match_live k h.second h.first _ _).mp off
  change amount d < n at room
  cases f with
  | more _ x _ _ => simp [owns,x] at own
  | same e =>
    have eq : amount c=amount d := congrArg Cube.stake e
    have hc : (decode c).exponent < l := by
      rw [e]
      rcases h.allowA with rfl|p
      · exact hd
      exact from_price (room.trans_le p)
    rw [owns] at own
    refine ⟨(match_live l hb ha _ _).mpr ⟨hc,by rwa [owns,e],
      eq.trans_lt (room.trans_le h.addA)⟩,h.award _ (stake_pos d) eq.ge (Or.inl eq),
      Frame.same (taken hc hd e)⟩

theorem Shift.applies (h : Shift k l n m a b C) : C * F k n m ≤ F l a b := by
  have hn : 0 < n := Nat.zero_lt_of_lt h.first
  have hm : 0 < m := Nat.zero_lt_of_lt h.second
  have hb := hm.trans_le h.addB
  have ha := hn.trans_le h.addA
  have p := h.comparison.opening (i:=-1) (j:=1)
    (by rw [scale_eval,chance,chance]; linarith) (.same rfl)
  rw [scale_eval,price l hb ha,price k hm hn] at p
  linarith only [p,flip l ha hb,congrArg (C*·) (flip k hn hm)]

#print axioms Shift.applies
end DoubleSix.Contest
