import DoubleSix.ExpPost

/-! Transfer either direction of a price comparison to two layers
with ordinary scoring. Match only offers by a maximizer on the left
or a minimizer on the right. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt DoubleSix.Series
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Boundary

variable {k l h n m : ℕ} {A L : ℝ}

structure Tracks (h : ℕ) (r : Terms (Capped k)) (t : Terms (Capped l))
    (R : Capped k → Capped l → Prop) : Prop where
  start : R none none
  same : ∀ {c d}, R c d → decode c=decode d
  bound : ∀ {c d}, R c d → amount c ≤ 2^(h+2)
  left : ∀ {c d}, R c d → r.canOffer false c = true →
    t.canOffer false d = true ∧ R (accept false c) (accept false d)
  right : ∀ {c d}, R c d → t.canOffer true d = true →
    r.canOffer true c = true ∧ R (accept true c) (accept true d)

theorem Tracks.opening {u v : Units} {i j : ℝ}
    {x y : Bool → ℕ → Bool} {g f : Bool → ℕ → ℝ} {R : Capped k → Capped l → Prop}
    (track : Tracks h (layer k false x g) (layer l false y f) R)
    (org : u.eval i ≤ v.eval j)
    (pay : ∀ p a, 0 < a → a ≤ depth h → u.eval (g p a) ≤ v.eval (f p a)) :
    u.eval (openingValue (layer k false x g)) ≤ v.eval (openingValue (layer l false y f)) := by
  have pass {c d} (cd : R c d) (p : Bool) :
      u.eval (g p (amount c)) ≤ v.eval (f p (amount d)) := by
    rw [← show amount c=amount d from congrArg Cube.stake (track.same cd)]
    exact pay _ _ (stake_pos c) ((track.bound cd).trans (Nat.le_mul_of_pos_right _ (by decide : 0 < 3)))
  have cmp : Twin (layer k false x g) (layer l false y f) R u v := by
    constructor
    · constructor
      · exact fun _ => ⟨rfl,rfl⟩
      · intro c d cd p side
        change u.eval (g p (Cube.stake (decode c)*Cube.factor side false (decode c))) ≤
          v.eval (f p (Cube.stake (decode d)*Cube.factor side false (decode d)))
        rw [← track.same cd,award_points]
        exact pay _ _ (payout _ _ (track.bound cd)).1 (payout _ _ (track.bound cd)).2
      intro c d cd yes
      obtain ⟨valid,next⟩ := track.left cd yes
      exact Or.inr ⟨valid,pass cd _,next⟩
    intro c d cd yes
    obtain ⟨valid,next⟩ := track.right cd yes
    exact ⟨valid,pass cd _,next⟩
  exact cmp.opening org track.start

theorem top_track (hn : 1 < n) (hm : 1 < m) (mk : m ≤ 2^k) (enough : 2^h ≤ m) :
    Tracks h (stage k n m) (book h A L) (Bridge h) := by
  constructor
  · exact Bridge.start
  · exact fun cd => cd.1
  · intro c d cd
    rw [cd.size]
    exact amount_le d
  · intro c d cd yes
    obtain ⟨hc,own,_⟩ := (match_live k hn hm _ _).mp yes
    rw [cd.1] at hc
    rw [owns,cd.1] at own
    have room : (decode d).exponent ≤ h := by
      rcases cd.2 with e|e
      · exact e
      simp [e] at own
    have hd : (decode d).exponent < h+2 := by omega
    refine ⟨(allowed (h+2) (h+1) h A L false d).mpr ⟨hd,own,price_lt (Nat.lt_succ_of_le room)⟩,
      taken (cd.1.symm ▸ hc) hd cd.1,Or.inr (tick hd).2⟩
  intro c d cd yes
  obtain ⟨hd,own,room⟩ := (allowed (h+2) (h+1) h A L true d).mp yes
  change amount d < 2^h at room
  have ok := room.trans_le enough
  have ok' := cd.size.trans_lt ok
  have hc := from_price (ok'.trans_le mk)
  refine ⟨(match_live k hn hm _ _).mpr ⟨hc,by rwa [owns,cd.1],ok'⟩,
    taken hc hd cd.1,Or.inl ?_⟩
  rw [accept_spec _ _ hd]
  exact from_price room

def LowerLink (h : ℕ) (c : Capped (h+2)) (d : Capped k) :=
  decode c=decode d ∧ ((decode c).exponent ≤ h+1 ∨ (decode c).owner = some false)

theorem low_track (hn : 1 < n) (hm : 1 < m) (nk : n ≤ 2^k) (enough : 2^(h+1) ≤ n) :
    Tracks h (extended h A L) (stage k n m) (LowerLink h) := by
  constructor
  · exact ⟨rfl,Or.inl (Nat.zero_le _)⟩
  · exact fun cd => cd.1
  · exact fun cd => amount_le _
  · intro c d cd yes
    obtain ⟨hc,own,room⟩ := (allowed (h+2) (h+1) (h+2) A L false c).mp yes
    change amount c < 2^(h+1) at room
    have ok : amount d < n := (congrArg Cube.stake cd.1).symm.trans_lt (room.trans_le enough)
    have hd := from_price (ok.trans_le nk)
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

#print axioms top_track
#print axioms low_track
end DoubleSix.Exponential
