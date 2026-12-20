import DoubleSix.TiltRights

/-! If the first player can avoid a negative tilted opening against a
personal limit k, a proportional match deficit can still leave a
nonvanishing chance to win. No unlimited expectations appear here. -/
namespace DoubleSix.Tilt
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Contest
open DoubleSix.Coordinate DoubleSix.Boundary

variable {N k n m a b : ℕ} {r : ℝ}

def Floor (k N : ℕ) (r : ℝ) (z : ℕ) :=
  ∀ i j : ℕ, i ≤ N → j ≤ N → i+j < z → r*j-i ≤ 14*N*F k i j

theorem factor_nonneg (N : ℕ) : 0 ≤ 14*(N:ℝ) := by positivity

/-- A sufficient local test for a change of units from a tilted
one-game value to a match value. At a continuing win the points agree.
Extra losses can be charged to the tilted game. -/
theorem Joint.priced (hn : 1<n) (hm : 1<m) (nN : n ≤ N) (mN : m ≤ N)
    (Nk : N ≤ 2^k) (u v : Units)
    (win : ∀ a b, a ≤ 12*N → 0 < b → (a=b ∨ n ≤ b) →
      u.eval (reward r false a) ≤ v.eval (prizes k n m false b))
    (lose : ∀ a b, b ≤ a → 0 < b →
      u.eval (reward r true a) ≤ v.eval (prizes k n m true b)) :
    Twin (trial (k+1) k r) (stage k n m) (Joint N n) u v := by
  constructor
  · constructor
    · exact fun _ => ⟨rfl,rfl⟩
    · intro c d cd p l
      change u.eval (reward r p (Cube.stake (decode c)*Cube.factor l false (decode c))) ≤
        v.eval (prizes k n m p (Cube.stake (decode d)*Cube.factor l false (decode d)))
      rw [award_points l c,award_points l d]
      obtain ⟨weak,cap,same⟩ := cd.amounts
      have pd := (payout d l le_rfl).1
      have big : amount c * Cube.factor l false Cube.center ≤ 12*N :=
        (payout _ l cap).2.trans (by omega)
      cases p
      · apply win _ _ big pd
        rcases same with h|h
        · exact Or.inl (congrArg (·*_) h)
        exact Or.inr (h.trans (Nat.le_mul_of_pos_right _ (terminal l).1))
      exact lose _ _ (Nat.mul_le_mul_right _ weak) pd
    intro c d cd opt
    rcases cd.maximizer (r:=r) hn hm nN Nk opt with e|⟨legal,size,after⟩
    · exact Or.inl e
    refine Or.inr ⟨legal,?_,after⟩
    exact win _ _ (cd.amounts.2.1.trans (by omega)) (stake_pos d) (Or.inl size)
  intro c d cd opt
  obtain ⟨legal,size,after⟩ := cd.minimizer hn hm mN Nk opt r
  refine ⟨legal,?_,after⟩
  exact lose _ _ size.ge (stake_pos d)

section
variable (hz : Floor k N r (n+m)) (hn : 1<n) (hm : 1<m)
    (nN : n ≤ N) (mN : m ≤ N) (lo : 1 ≤ r) (hi : r ≤ 2)
include hz hn hm nN mN

theorem Floor.gain (small : a ≤ 12*N) (p : 0 < b) (matchup : a=b ∨ n ≤ b)
    (hi : r ≤ 2) :
    reward r false a + (r*m-n) ≤ 14*N*probability.eval (prizes k n m false b) := by
  rw [gains k hn hm p]
  change (a:ℝ) + (r*m-n) ≤ 14*N*F k (n-b) m
  by_cases won : n ≤ b
  · rw [Nat.sub_eq_zero_of_le won,F,if_pos rfl,mul_one]
    have cap : (a:ℝ) ≤ 12*N := by exact_mod_cast small
    have large : (m:ℝ) ≤ N := by exact_mod_cast mN
    linarith only [cap,large,Nat.cast_nonneg (α:=ℝ) n,
      mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg m)]
  have v := hz (n-b) m (by omega) mN (by omega)
  rw [Nat.cast_sub (le_of_not_ge won)] at v
  rw [matchup.resolve_right won]
  linarith only [v]

theorem Floor.loss (more : b ≤ a) (p : 0 < b) (lo : 1 ≤ r) :
    reward r true a + (r*m-n) ≤ 14*N*probability.eval (prizes k n m true b) := by
  rw [loses k hn hm p]
  change -(r*a) + (r*m-n) ≤ 14*N*F k n (m-b)
  have v := hz n (m-b) nN (by omega) (by omega)
  have e : (m:ℝ) ≤ a + ((m-b:ℕ):ℝ) := by exact_mod_cast (show m ≤ a+(m-b) by omega)
  linarith only [v,mul_le_mul_of_nonneg_left e (zero_le_one.trans lo)]

include lo hi
theorem Floor.compare (Nk : N ≤ 2^k) :
    Twin (trial (k+1) k r) (stage k n m) (Joint N n) (shift (r*m-n))
      (timesP (14*N) (factor_nonneg N)) := by
  apply Joint.priced hn hm nN mN Nk
  · intro a b ha hb he
    rw [shift_eval,times_eval]
    exact hz.gain hn hm nN mN ha hb he hi
  intro a b ha hb
  rw [shift_eval,times_eval]
  exact hz.loss hn hm nN mN ha hb lo

theorem Floor.interior (Nk : N ≤ 2^k) :
    W k r+(r*m-n) ≤ 14*N*F k n m := by
  have h := (hz.compare hn hm nN mN lo hi Nk).opening
    (i:=-(r*m-n)) (j:=-1) (by rw [shift_eval,times_eval,chance]; norm_num)
    (.same rfl (show 1 ≤ 2*N by omega))
  rwa [shift_eval,times_eval,price k (by omega : 0<n) (by omega : 0<m)] at h

end

theorem match_lower (hk : 0 < k) (Nk : N ≤ 2^k) (lo : 1 ≤ r) (hi : r ≤ 2)
    (test : 0 ≤ W k r) (nN : n ≤ N) (mN : m ≤ N) :
    r*m-n ≤ 14*N*F k n m := by
  suffices base : ∀ z, Floor k N r z from base (n+m+1) n m nN mN (by omega)
  intro z
  induction z with
  | zero => intro i j _ _ l; omega
  | succ z prev =>
    intro i j iN jN len
    have pos := factor_nonneg N
    have cap : r*j ≤ 2*(N:ℝ) :=
      (mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg j)).trans
        (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr jN) (by norm_num))
    by_cases a : i=0
    · rw [F,if_pos a]
      linarith only [cap,Nat.cast_nonneg (α:=ℝ) i,pos]
    by_cases b : i ≤ j
    · linarith only [cap,Nat.cast_nonneg (α:=ℝ) i,pos,
        mul_le_mul_of_nonneg_left (ahead hk (by omega : 0 < i) b) pos]
    by_cases c : j ≤ 1
    · have w := mul_nonneg pos (baseline hk i j).1
      by_cases y : j=0
      · rw [y,Nat.cast_zero,mul_zero]
        exact (sub_nonpos.mpr (Nat.cast_nonneg i)).trans (by simpa [y] using w)
      have two : (2:ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
      have q : (j:ℝ)=1 := by exact_mod_cast (show j=1 by omega)
      rw [q,mul_one]
      linarith only [w,hi,two]
    have p : Floor k N r (i+j) :=
      fun x y xN yN lt => prev x y xN yN (by omega)
    exact (le_add_of_nonneg_left test).trans
      (p.interior (by omega) (by omega) iN jN lo hi Nk)

#print axioms Floor.interior
#print axioms match_lower
end DoubleSix.Tilt
