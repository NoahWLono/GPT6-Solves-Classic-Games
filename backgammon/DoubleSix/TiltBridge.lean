import DoubleSix.TiltGame

/-! Embed a tilted game of smaller exponent limit l into an ambient
cube with limit k. Beyond the personal limit h the minimizer owns. -/
namespace DoubleSix.Tilt
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Contest
open DoubleSix.Coordinate DoubleSix.Boundary

variable {k l h n m : ℕ} {r : ℝ} {c : Capped k} {d : Capped l}

structure Limits (k l h : ℕ) : Prop where
  ambient : l ≤ k
  ceiling : l ≤ h+1
  active : k=l ∨ l=h+1

theorem compareLimits (k h : ℕ) : Limits k (min k (h+1)) h :=
  ⟨min_le_left _ _,min_le_right _ _,by omega⟩

def Bridge (h : ℕ) (c : Capped k) (d : Capped l) :=
  decode c=decode d ∧ ((decode d).exponent ≤ h ∨ (decode d).owner = some true)

theorem Bridge.size (b : Bridge h c d) : amount c=amount d :=
  congrArg Cube.stake b.1

theorem Bridge.start : Bridge h (none : Capped k) (none : Capped l) :=
  ⟨rfl,Or.inl (Nat.zero_le _)⟩

theorem Bridge.maximizer (b : Bridge h c d) (lim : Limits k l h)
    (hc : (decode c).exponent < k) (own : owns false c) (r : ℝ) :
    (trial l h r).canOffer false d = true ∧
      Bridge h (accept false c) (accept false d) := by
  rw [b.1] at hc
  rw [owns,b.1] at own
  have small : (decode d).exponent ≤ h := by
    rcases b.2 with a|a
    · exact a
    simp [a] at own
  have hd : (decode d).exponent < l := by
    rcases lim.active with a|a <;> omega
  refine ⟨(offer _ _ _ _ _).mpr ⟨hd,own,Or.inl rfl⟩,
    taken (b.1.symm ▸ hc) hd b.1,Or.inr (tick hd).2⟩

theorem Bridge.minimizer (b : Bridge h c d) (lim : Limits k l h)
    (off : (trial l h r).canOffer true d = true) :
    (decode c).exponent < k ∧ owns true c ∧ amount c < 2^h ∧
      Bridge h (accept true c) (accept true d) := by
  obtain ⟨hd,own,room⟩ := (offer _ _ _ _ _).mp off
  have p := room.resolve_left (by decide)
  have hc : (decode c).exponent < k := by rw [b.1]; exact hd.trans_le lim.ambient
  refine ⟨hc,by rwa [owns,b.1],b.size.trans_lt p,taken hc hd b.1,Or.inl ?_⟩
  rw [accept_spec _ _ hd]
  exact from_price p

theorem trial_small {r : ℝ} (lo : 1 ≤ r) (kh : k ≤ h) :
    openingValue (trial k h r) ≤ 0 := by
  have pay (p : Bool) (j : ℕ) :
      reward r p j ≤ (if p then -(j:ℝ) else j) := by
    cases p
    · exact le_rfl
    exact neg_le_neg (le_mul_of_one_le_left (Nat.cast_nonneg _) lo)
  have u : Twin (trial k h r) (money k false) Eq unit unit := by
    constructor
    · constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · intro c d rel p y
        subst c
        rw [identity,identity]
        exact pay p (amount d * Cube.factor y false (decode d))
      intro c d rel off
      subst c
      have step := (offer _ _ r _ _).mp off
      refine Or.inr ⟨?_,le_rfl,rfl⟩
      change (money k false).canOffer false d = true
      simp only [money,layer,eligible,Bool.and_true,decide_eq_true_eq]
      exact ⟨step.1,step.2.1⟩
    intro c d rel off
    subst c
    simp only [money,layer,eligible,Bool.and_true,decide_eq_true_eq] at off
    exact ⟨(offer _ _ _ _ _).mpr ⟨off.1,off.2,Or.inr (price_lt (off.1.trans_le kh))⟩,
       by rw [identity,identity]; exact pay true (amount d),rfl⟩
  have e := u.opening (i:=0) (j:=0) le_rfl rfl
  rwa [identity,identity,Exchange.opening_fair] at e

theorem trial_at_one (h : ℕ) : 0 ≤ W h 1 := by
  have u : Twin (money h false) (trial (h+1) h 1)
      (fun c d => decode c = decode d) unit unit := by
    constructor
    · constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · intro c d eq p y
        simp [money,trial,quiet,layer,eq,reward]
      intro c d eq off
      change (money h false).canOffer false c = true at off
      simp only [money,layer,eligible,Bool.and_true,decide_eq_true_eq] at off
      have hc := off.1
      have hd : (decode d).exponent < h+1 := by rw [← eq]; omega
      refine Or.inr ⟨(offer _ _ 1 _ _).mpr ⟨hd,?_,Or.inl rfl⟩,?_,taken hc hd eq⟩
      · rw [owns,← eq]
        exact off.2
      simp [money,trial,quiet,layer,eq,reward]
    intro c d eq off
    have step := (offer _ _ _ _ _).mp off
    have hd := from_price (step.2.2.resolve_left (by decide))
    have hc : (decode c).exponent < h := by rwa [eq]
    refine ⟨?_,?_,taken hc step.1 eq⟩
    · simp only [money,layer,eligible,Bool.and_true,decide_eq_true_eq,eq]
      exact ⟨hd,step.2.1⟩
    simp [money,trial,layer,eq,reward]
  have e := u.opening (i:=0) (j:=0) le_rfl rfl
  rw [identity,identity,Exchange.opening_fair] at e
  exact e

#print axioms trial_small
#print axioms trial_at_one
end DoubleSix.Tilt
