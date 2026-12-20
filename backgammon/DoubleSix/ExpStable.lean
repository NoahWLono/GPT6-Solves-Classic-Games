import DoubleSix.ExpBound

/-! Stabilization of finite exponential tests. Past a win-base-dependent
threshold the additional minimizing options cannot change the value.
All comparisons are between finite games. -/
namespace DoubleSix.Exponential
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Boundary

variable {h k : ℕ} {A L B M : ℝ}

theorem more (inc : h ≤ k) :
    Tracks h (book k A L) (book h B M) (Bridge h) := by
  constructor
  · exact Bridge.start
  · exact fun cd => cd.1
  · intro c d cd
    rw [cd.size]
    exact amount_le d
  · intro c d cd yes
    obtain ⟨hc,own,_⟩ := (allowed _ _ _ _ _ _ _).mp yes
    rw [owns,cd.1] at own
    have room : (decode d).exponent ≤ h := by
      rcases cd.2 with e|e
      · exact e
      simp [e] at own
    have hd : (decode d).exponent < h+2 := by omega
    exact ⟨(allowed _ _ _ _ _ _ _).mpr ⟨hd,own,price_lt (Nat.lt_succ_of_le room)⟩,
      taken hc hd cd.1,Or.inr (tick hd).2⟩
  intro c d cd yes
  obtain ⟨hd,own,room⟩ := (allowed _ _ _ _ _ _ _).mp yes
  change amount d < 2^h at room
  have hc : (decode c).exponent < k+2 := by rw [cd.1]; omega
  refine ⟨(allowed _ _ _ _ _ _ _).mpr ⟨hc,by rwa [owns,cd.1],
    price_lt (show (decode c).exponent < k by rw [cd.1]; exact (from_price room).trans_le inc)⟩,
    taken hc hd cd.1,Or.inl ?_⟩
  rw [accept_spec _ _ hd]
  exact from_price room

theorem fewer (inc : h ≤ k) :
    Tracks h (extended h A L) (book k B M) (LowerLink h) := by
  constructor
  · exact ⟨rfl,Or.inl (Nat.zero_le _)⟩
  · exact fun cd => cd.1
  · exact fun _ => amount_le _
  · intro c d cd yes
    obtain ⟨hc,own,room⟩ := (allowed _ _ _ _ _ _ _).mp yes
    change amount c < 2^(h+1) at room
    have hd : (decode d).exponent < k+1 := by
      rw [← cd.1]
      exact (from_price room).trans_le (by omega)
    have hd' := hd.trans (Nat.lt_succ_self _)
    refine ⟨(allowed _ _ _ _ _ _ _).mpr ⟨hd',by rwa [owns,← cd.1],price_lt hd⟩,
      taken hc hd' cd.1,Or.inl ?_⟩
    rw [accept_spec _ _ hc]
    exact from_price room
  intro c d cd yes
  obtain ⟨hd,own,_⟩ := (allowed _ _ _ _ _ _ _).mp yes
  rw [owns,← cd.1] at own
  have hc : (decode c).exponent < h+2 := by
    rcases cd.2 with e|e
    · exact Nat.lt_succ_of_le e
    simp [e] at own
  exact ⟨(allowed _ _ _ _ _ _ _).mpr ⟨hc,own,price_lt hc⟩,taken hc hd cd.1,
    Or.inr (tick hc).2⟩

theorem antitone (A L : ℝ) (inc : h ≤ k) : J k A L ≤ J h A L := by
  have rel := more (A:=A) (B:=A) (L:=L) (M:=L) inc
  unfold book menu at rel
  have v := rel.opening (u:=unit) (v:=unit) (i:=0) (j:=0) le_rfl (fun _ _ _ _ => le_rfl)
  rw [identity,identity] at v
  exact v

theorem Big.stable (big : Big A h) (pl : 0 ≤ L) (up : L ≤ 1) (inc : h ≤ k) :
    J k A L = J h A L := by
  refine (antitone A L inc).antisymm ?_
  have rel := fewer (A:=A) (B:=A) (L:=L) (M:=L) inc
  unfold extended book menu at rel
  have v := rel.opening (u:=unit) (v:=unit) (i:=0) (j:=0) le_rfl (fun _ _ _ _ => le_rfl)
  rw [identity,identity] at v
  rw [← big.opening pl up]
  exact v

theorem Big.check (big : Big A h) (one : 1 < A) (pl : 0 < L) (up : L ≤ 1) :
    Test A L ↔ J h A L ≤ 1 := by
  refine ⟨?_,fun ok => ⟨one,pl,up,h,ok⟩⟩
  intro ok
  obtain ⟨k,pass⟩ := ok.proof
  rcases le_total k h with le|le
  · exact (antitone A L le).trans pass
  rw [← big.stable pl.le up le]
  exact pass

#print axioms antitone
#print axioms Big.stable
#print axioms Big.check
end DoubleSix.Exponential
