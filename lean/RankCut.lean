import ClockTransfer
import Verifier

namespace ClassicGames.History
open Retrograde
variable {S : Type} [DecidableEq S]

/-- High-ranked or absent rows make no finite-history claim. The draw
marker here means "not certified by this cut", not an evaluated draw. -/
def rankCut (c : Table S) : Table S :=
  ⟨fun p => if c.rank p < quietLimit then c.label p else .draw, c.rank⟩

/-- No global coverage premise: validate only the decisive rows below
the bound. Rank descent ensures every required reply stays below it. -/
theorem decisive_rank_cut (m : BoardMoves S) (c : Table S)
    (checked : ∀ q, c.rank q < quietLimit → c.label q ≠ .draw →
      checkAt (boardArena m) c q = true)
    (p : S) (g : Goal) (small : c.rank p < quietLimit)
    (label : c.label p = g.value) :
    Forces (fullArena m) g (some (initial p)) := by
  have cut_ok {q : S} {v : Value} (h : (rankCut c).label q = v)
      (nv : v ≠ .draw) : c.rank q < quietLimit ∧ c.label q = v := by
    by_cases hh : c.rank q < quietLimit
    · exact ⟨hh,by simpa [rankCut,hh] using h⟩
    · exact False.elim (nv (by simpa [rankCut,hh] using h.symm))
  have plan : ClockPlan m (rankCut c) c.rank := by
    constructor
    · intro q h
      by_cases hn : c.rank q < quietLimit
      · exact hn
      · exact False.elim (h (by simp [rankCut,hn]))
    · intro q ht hw
      obtain ⟨hs,hv⟩ := cut_ok hw (by decide)
      have hc := checked q hs (by simp [hv])
      have eq : (boardArena m).moves q = (m q).map Prod.fst := rfl
      simp [checkAt,ht,hv,eq,List.any_eq_true,and_assoc] at hc
      obtain ⟨v,hm,hl,hd⟩ := hc
      have hsmall : c.rank v < quietLimit := Nat.lt_trans hd hs
      rcases hm with hm|hm
      · exact ⟨(v,false),hm,by simp [rankCut,hsmall,hl],hd,Or.inr (Nat.succ_le_of_lt hd)⟩
      · exact ⟨(v,true),hm,by simp [rankCut,hsmall,hl],hd,Or.inr (Nat.succ_le_of_lt hd)⟩
    · intro q ht hl pb hm
      obtain ⟨hs,hv⟩ := cut_ok hl (by decide)
      have hc := checked q hs (by simp [hv])
      have eq : (boardArena m).moves q = (m q).map Prod.fst := rfl
      simp [checkAt,ht,hv,eq,List.all_eq_true] at hc
      obtain ⟨v,b⟩ := pb
      cases b
      · obtain ⟨hw,hd⟩ := (hc v).1 hm
        have hsmall : c.rank v < quietLimit := Nat.lt_trans hd hs
        exact ⟨by simp [rankCut,hsmall,hw],hd,Or.inr (Nat.succ_le_of_lt hd)⟩
      · obtain ⟨hw,hd⟩ := (hc v).2 hm
        have hsmall : c.rank v < quietLimit := Nat.lt_trans hd hs
        exact ⟨by simp [rankCut,hsmall,hw],hd,Or.inr (Nat.succ_le_of_lt hd)⟩
  have termOk (q : S) (v : Value) (ne : (rankCut c).label q ≠ .draw)
      (ht : (boardArena m).terminal q = some v) : (rankCut c).label q = v := by
    obtain ⟨hs,hr⟩ := cut_ok (q := q) rfl ne
    have h := checked q hs (by rw [hr]; exact ne)
    simpa [checkAt,ht,← hr] using h
  exact clock_policy_forces_of_terminals m (rankCut c) termOk c.rank plan
    (initial p) g (quietInitial _ _ _ small) (by simpa [initial,rankCut,small] using label)

#print axioms decisive_rank_cut
end ClassicGames.History
