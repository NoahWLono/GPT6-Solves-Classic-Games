import DoubleSix.ExpLocal

/-! A sufficient cap for the lower comparison depends only on the
exponential test horizon. The score can be arbitrarily far away. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt DoubleSix.Series
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Boundary

variable {A L c : ℝ} {h k n m : ℕ}

theorem height_track (hn : 1 < n) (hm : 1 < m) (inc : h < k) (enough : 2^(h+1) ≤ n) :
    Tracks h (extended h A L) (stage k n m) (LowerLink h) := by
  constructor
  · exact ⟨rfl,Or.inl (Nat.zero_le _)⟩
  · exact fun cd => cd.1
  · exact fun cd => amount_le _
  · intro c d cd yes
    obtain ⟨hc,own,room⟩ := (allowed (h+2) (h+1) (h+2) A L false c).mp yes
    change amount c < 2^(h+1) at room
    have ok : amount d < n := (congrArg Cube.stake cd.1).symm.trans_lt (room.trans_le enough)
    have hd : (decode d).exponent < k := by
      rw [← cd.1]
      exact (from_price room).trans_le inc
    refine ⟨(match_live k hn hm _ _).mpr ⟨hd,by rwa [owns,← cd.1],ok⟩,
      taken hc hd cd.1,Or.inl ?_⟩
    rw [accept_spec _ _ hc]
    exact from_price room
  intro c d cd yes
  obtain ⟨hd,own,_⟩ := (match_live k hn hm _ _).mp yes
  rw [owns,← cd.1] at own
  have hc : (decode c).exponent < h+2 := by
    rcases cd.2 with e|e
    · exact Nat.lt_succ_of_le e
    simp [e] at own
  exact ⟨(allowed (h+2) (h+1) (h+2) A L true c).mpr ⟨hc,own,price_lt hc⟩,taken hc hd cd.1,
    Or.inr (tick hc).2⟩

theorem lower_at_height (big : Big A h) (pl : 0 ≤ L) (up : L ≤ 1)
    (hn : 1 < n) (hm : 1 < m) (inc : h < k) (room : 2^(h+1) ≤ n)
    (pos : 0 ≤ c)
    (gain : ∀ j : ℕ, 0 < j → j ≤ depth h → c*A^j ≤ F k (n-j) m)
    (loss : ∀ j : ℕ, 0 < j → j ≤ depth h → c*L^j ≤ F k n (m-j)) :
    c * J h A L ≤ F k n m := by
  have align := height_track (A:=A) (L:=L) hn hm inc room
  unfold stage matchLayer extended menu at align
  have allow (p j) (pj : 0 < j) (cap : j ≤ depth h) :
      (scale c pos).eval (prize A L p j) ≤ probability.eval (prizes k n m p j) := by
    rw [scaled]
    cases p
    · rw [gains _ hn hm pj]
      exact gain _ pj cap
    rw [loses _ hn hm pj]
    exact loss _ pj cap
  have q := align.opening (u:=scale c pos) (v:=probability) (i:=0) (j:=-1)
    (by norm_num [Boundary.chance]) allow
  rw [scaled] at q
  rw [← big.opening pl up]
  exact q.trans (Contest.price k (by omega : 0 < n) (by omega : 0 < m)).le

#print axioms height_track
#print axioms lower_at_height
end DoubleSix.Exponential
