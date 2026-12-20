import DoubleSix.TiltBridge

/-! Exponential upper estimates only use one negative or zero money
test, as long as both the test's and the match's caps are respected. -/
namespace DoubleSix.Tilt
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Contest
open DoubleSix.Coordinate DoubleSix.Boundary

variable {k l h n m : ℕ} {u v : Units} {r : ℝ}

def Awards (k h n m : ℕ) (r : ℝ) (u v : Units) :=
  ∀ (p : Bool) (j : ℕ), 0 < j → j ≤ 6 * 2^h →
    u.eval (prizes k n m p j) ≤ v.eval (reward r p j)

theorem money_test (k : ℕ) (lo : 1 ≤ r) (test : W h r ≤ 0) :
    openingValue (trial (min k (h+1)) h r) ≤ 0 := by
  by_cases e : k ≤ h
  · rw [min_eq_left (by omega : k ≤ h+1)]
    exact trial_small lo e
  rw [min_eq_right (by omega : h+1 ≤ k)]
  exact test

theorem Bridge.small {c : Capped k} {d : Capped l} (cd : Bridge h c d)
    (lim : Limits k l h) : amount c ≤ 2*2^h := by
  rw [cd.size,mul_comm,← pow_succ]
  exact price_le ((bound d).trans lim.ceiling)

theorem Awards.twin (a : Awards k h n m r u v) (lim : Limits k l h)
    (hn : 1 < n) (hm : 1 < m) (enough : 2^h < m) :
    Twin (stage k n m) (trial l h r) (Bridge h) u v := by
  constructor
  · constructor
    · exact fun _ => ⟨rfl,rfl⟩
    · intro c d cd p y
      change u.eval (prizes k n m p (Cube.stake (decode c)*Cube.factor y false (decode c))) ≤
        v.eval (reward r p (Cube.stake (decode d)*Cube.factor y false (decode d)))
      rw [award_points,award_points y d,← cd.1]
      have e := payout c y (cd.small lim)
      exact a p _ e.1 (e.2.trans (by omega))
    intro c d cd opt
    change (stage k n m).canOffer false c = true at opt
    have g := (match_live k hn hm _ _).mp opt
    obtain ⟨yes,next⟩ := cd.maximizer lim g.1 g.2.1 r
    refine Or.inr ⟨yes,?_,next⟩
    change u.eval (prizes k n m false (amount c)) ≤ v.eval (reward r false (amount d))
    rw [← cd.size]
    exact a _ _ (stake_pos c) ((cd.small lim).trans (by omega))
  intro c d cd opt
  obtain ⟨level,own,room,paid⟩ := cd.minimizer lim opt
  refine ⟨(match_live k hn hm _ _).mpr ⟨level,own,room.trans enough⟩,?_,paid⟩
  change u.eval (prizes k n m true (amount c)) ≤ v.eval (reward r true (amount d))
  rw [← cd.size]
  exact a _ _ (stake_pos c) (by omega)

theorem Awards.lift (a : Awards k h n m r u v)
    (hn : 1 < n) (hm : 1 < m) (enough : 2^h < m)
    (lo : 1 ≤ r) (test : W h r ≤ 0)
    (start : u.eval (-1) ≤ v.eval 0) :
    u.eval (openingValue (stage k n m)) ≤ v.eval 0 :=
  ((a.twin (compareLimits k h) hn hm enough).opening start Bridge.start).trans
    (v.mono (money_test k lo test))

#print axioms Awards.lift
end DoubleSix.Tilt
