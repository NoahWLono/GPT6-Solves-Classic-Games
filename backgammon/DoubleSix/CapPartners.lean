import DoubleSix.RateLimit
import DoubleSix.HeatEdge

/-! Compare a symmetric cap with the two personal-limit auxiliary
games used in the unrestricted tournament rate theorem. -/
namespace DoubleSix.CapRate
open DoubleSix.Full DoubleSix.Arena DoubleSix.Rules DoubleSix.Tilt DoubleSix.Exponential
open DoubleSix.Coordinate DoubleSix.Contest DoubleSix.Boundary
noncomputable section
variable {h k : ℕ} {A L : ℝ}

def matchGame (k : ℕ) (A L : ℝ) := layer k false (fun _ _ => true) (prize A L)
def Jc (k : ℕ) (A L : ℝ) := Heat.H k (prize A L)

theorem offer (k : ℕ) (A L : ℝ) (p : Bool) (c : Capped k) :
    (matchGame k A L).canOffer p c = true ↔ (decode c).exponent < k ∧ owns p c := by
  simp [matchGame,layer,eligible,owns,and_assoc]

theorem less (A L : ℝ) (inc : h ≤ k) : Jc k A L ≤ J h A L := by
  have rel : Tracks h (matchGame k A L) (book h A L) (Bridge h) := by
    constructor
    · exact Bridge.start
    · exact fun cd => cd.1
    · intro c d cd
      rw [cd.size]
      exact amount_le d
    · intro c d cd yes
      obtain ⟨hc,own⟩ := (offer _ _ _ _ _).mp yes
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
    have hc : (decode c).exponent < k := by rw [cd.1]; exact (from_price room).trans_le inc
    refine ⟨(offer _ _ _ _ _).mpr ⟨hc,by rwa [owns,cd.1]⟩,
      taken hc hd cd.1,Or.inl ?_⟩
    rw [accept_spec _ _ hd]
    exact from_price room
  unfold matchGame book menu at rel
  have v := rel.opening (u:=unit) (v:=unit) (i:=0) (j:=0) le_rfl (fun _ _ _ _ => le_rfl)
  rw [identity,identity] at v
  exact v

theorem greater (A L : ℝ) (inc : h < k) : openingValue (extended h A L) ≤ Jc k A L := by
  have rel : Tracks h (extended h A L) (matchGame k A L) (LowerLink h) := by
    constructor
    · exact ⟨rfl,Or.inl (Nat.zero_le _)⟩
    · exact fun cd => cd.1
    · exact fun _ => amount_le _
    · intro c d cd yes
      obtain ⟨hc,own,room⟩ := (allowed _ _ _ _ _ _ _).mp yes
      change amount c < 2^(h+1) at room
      have hd : (decode d).exponent < k := by
        rw [← cd.1]
        exact (from_price room).trans_le (by omega)
      refine ⟨(offer _ _ _ _ _).mpr ⟨hd,by rwa [owns,← cd.1]⟩,
        taken hc hd cd.1,Or.inl ?_⟩
      rw [accept_spec _ _ hc]
      exact from_price room
    intro c d cd yes
    obtain ⟨hd,own⟩ := (offer _ _ _ _ _).mp yes
    rw [owns,← cd.1] at own
    have hc : (decode c).exponent < h+2 := by
      rcases cd.2 with e|e
      · exact Nat.lt_succ_of_le e
      simp [e] at own
    exact ⟨(allowed _ _ _ _ _ _ _).mpr ⟨hc,own,price_lt hc⟩,taken hc hd cd.1,
      Or.inr (tick hc).2⟩
  unfold extended menu matchGame at rel
  have v := rel.opening (u:=unit) (v:=unit) (i:=0) (j:=0) le_rfl (fun _ _ _ _ => le_rfl)
  rw [identity,identity] at v
  exact v

theorem stable (big : Big A h) (pl : 0 ≤ L) (up : L ≤ 1) (inc : h < k) :
    Jc k A L = J h A L := by
  refine (less A L inc.le).antisymm ?_
  rw [← big.opening pl up]
  exact greater A L inc

#print axioms less
#print axioms stable
end
end DoubleSix.CapRate
