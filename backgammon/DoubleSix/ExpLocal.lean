import DoubleSix.ExpCouple

/-! A single game controls both directions of exponential comparisons
at scores away from the two boundaries. Only finitely many point prices
are needed, even when the match cap is arbitrarily high. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Boundary

variable {A L c : ℝ} {h k n m : ℕ}

theorem upper (hn : 1 < n) (hm : 1 < m) (mk : m ≤ 2^k) (room : 2^h ≤ m)
    (pos : 0 ≤ c)
    (gain : ∀ j : ℕ, 0 < j → j ≤ depth h → F k (n-j) m ≤ c*A^j)
    (loss : ∀ j : ℕ, 0 < j → j ≤ depth h → F k n (m-j) ≤ c*L^j) :
    F k n m ≤ c * J h A L := by
  have align := top_track (A:=A) (L:=L) hn hm mk room
  unfold stage matchLayer book menu at align
  have allow (p j) (pj : 0 < j) (cap : j ≤ depth h) :
      probability.eval (prizes k n m p j) ≤ (scale c pos).eval (prize A L p j) := by
    rw [scaled]
    cases p
    · rw [gains _ hn hm pj]
      exact gain _ pj cap
    rw [loses _ hn hm pj]
    exact loss _ pj cap
  have q := align.opening (u:=probability) (v:=scale c pos) (i:=-1) (j:=0)
    (by norm_num [Boundary.chance]) allow
  rw [scaled] at q
  exact (Contest.price k (by omega : 0 < n) (by omega : 0 < m)).ge.trans q

theorem lower (big : Big A h) (pl : 0 ≤ L) (up : L ≤ 1)
    (hn : 1 < n) (hm : 1 < m) (nk : n ≤ 2^k) (room : 2^(h+1) ≤ n)
    (pos : 0 ≤ c)
    (gain : ∀ j : ℕ, 0 < j → j ≤ depth h → c*A^j ≤ F k (n-j) m)
    (loss : ∀ j : ℕ, 0 < j → j ≤ depth h → c*L^j ≤ F k n (m-j)) :
    c * J h A L ≤ F k n m := by
  have align := low_track (A:=A) (L:=L) hn hm nk room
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

#print axioms upper
#print axioms lower
end DoubleSix.Exponential
