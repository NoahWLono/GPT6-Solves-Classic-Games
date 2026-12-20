import DoubleSix.TiltGame

/-! Couple the cubes in the tilted-money lower bound. After an extra
offer at a sufficient stake the responder owns in the tilted game and
the offerer owns in the match. No further offers are needed. -/
namespace DoubleSix.Tilt
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Contest
open DoubleSix.Coordinate DoubleSix.Boundary

variable {N k n m : ℕ} {r : ℝ} {c : Capped (k+1)} {d : Capped k}

inductive Joint (N n : ℕ) (c : Capped (k+1)) (d : Capped k) : Prop
  | same (eq : decode c=decode d) (small : amount d ≤ 2*N)
  | extra (lc : (decode c).owner = some true) (rd : (decode d).owner = some false)
      (size : amount c = 2*amount d) (enough : n ≤ amount d) (small : amount d ≤ 2*N)

theorem Joint.amounts (h : Joint N n c d) :
    amount d ≤ amount c ∧ amount c ≤ 4*N ∧ (amount c=amount d ∨ n ≤ amount d) := by
  cases h with
  | same e s =>
    have eq : amount c=amount d := congrArg Cube.stake e
    omega
  | extra _ _ _ _ _ => omega

theorem Joint.maximizer (rel : Joint N n c d)
    (hn : 1<n) (hm : 1<m) (nN : n ≤ N) (Nk : N ≤ 2^k)
    (able : (trial (k+1) k r).canOffer false c = true) :
    Joint N n (accept false c) d ∨
      ((stage k n m).canOffer false d = true ∧ amount c=amount d ∧
        Joint N n (accept false c) (accept false d)) := by
  obtain ⟨hc,own,_⟩ := (offer _ _ _ _ _).mp able
  cases rel with
  | extra a _ _ _ _ => simp [owns,a] at own
  | same eq size =>
    rw [owns,eq] at own
    have am : amount c=amount d := congrArg Cube.stake eq
    by_cases x : amount d < n
    · have hd := from_price (x.trans_le (nN.trans Nk))
      refine Or.inr ⟨(match_live _ hn hm _ _).mpr ⟨hd,own,x⟩,am,
        Joint.same (taken hc hd eq) ?_⟩
      rw [(tick hd).1]
      omega
    left
    exact Joint.extra (tick hc).2 (right_owner own (by unfold amount at x; omega))
      ((tick hc).1.trans (congrArg (2*·) am)) (le_of_not_gt x) size

theorem Joint.minimizer (rel : Joint N n c d)
    (hn : 1<n) (hm : 1<m) (mN : m ≤ N) (Nk : N ≤ 2^k)
    (able : (stage k n m).canOffer true d = true) (r : ℝ) :
    (trial (k+1) k r).canOffer true c = true ∧ amount c=amount d ∧
      Joint N n (accept true c) (accept true d) := by
  obtain ⟨hd,own,x⟩ := (match_live _ hn hm _ _).mp able
  change amount d < m at x
  cases rel with
  | extra _ a _ _ _ => simp [owns,a] at own
  | same eq _ =>
    have hc : (decode c).exponent < k+1 := by rw [eq]; omega
    have a : amount c=amount d := congrArg Cube.stake eq
    refine ⟨(offer _ _ _ _ _).mpr ⟨hc,?_,Or.inr ?_⟩,a,Joint.same (taken hc hd eq) ?_⟩
    · rwa [owns,eq]
    · omega
    rw [(tick hd).1]
    omega

#print axioms Joint.maximizer
#print axioms Joint.minimizer
end DoubleSix.Tilt
