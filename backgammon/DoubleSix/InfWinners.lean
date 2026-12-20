import DoubleSix.CellFinite
import DoubleSix.InfRigid

/-! Transfer each maximizing pair as well as its objective. A finite
set has no nonconstant infinitesimal variations. -/
namespace DoubleSix.MatchRate
open DoubleSix.Inf DoubleSix.Surface DoubleSix.Exponential DoubleSix.Cell
open DoubleSix.Full DoubleSix.Arena Hyperreal Real Filter
noncomputable section

variable {n m : ℕ} {u : Bases}

theorem optimal_iff (ok : Test u.1 u.2) (n m : ℕ) :
    Optimal n m u ↔ u.1^n*u.2^m = exp (rate n m) := by
  have e : exp (score n m u) = u.1^n*u.2^m := by
    rw [score,bid_exp,neg_neg,exp_log (zero_lt_one.trans ok.gain),exp_log ok.loss]
  rw [← e]
  exact ⟨fun h => congrArg exp h.2,fun h => ⟨ok,le_antisymm (exp_le_exp.mp h.le) (exp_le_exp.mp h.ge)⟩⟩

theorem moved (p : Shift) (best : Optimal n m u) :
    ∀ᶠ i in hyperfilter ℕ, Optimal n m (p.atStep u.1 i,p.atStep u.2 i) := by
  have showProduct := ((p.itself u.1).pow n).mul ((p.itself u.2).pow m)
  rw [(optimal_iff best.1 n m).mp best] at showProduct
  have eq := showProduct.eq (p.constant (algebraic_rate n m))
  filter_upwards [p.approved _ _ best.1,eq] with i test same
  exact (optimal_iff (u:=(p.atStep u.1 i,p.atStep u.2 i)) test n m).mpr same

theorem apart (p : Shift) (a b : ℝ) :
    ∀ᶠ i in hyperfilter ℕ, p.atStep a i = b → a = b := by
  rcases lt_trichotomy a b with h|h|h
  · have ne : ofSeq (p.atStep a) < ofSeq (fun _ => b) := by
      rw [show ofSeq _ = _ from p.itself a]
      exact (p.near _).lt (isSt_refl_real b) h
    exact (ofSeq_lt_ofSeq.mp ne).mono fun _ w e => False.elim (w.ne e)
  · exact Eventually.of_forall (fun _ _ => h)
  have ne : ofSeq (fun _ => b) < ofSeq (p.atStep a) := by
    rw [show ofSeq _ = _ from p.itself a]
    exact (isSt_refl_real b).lt (p.near _) h
  exact (ofSeq_lt_ofSeq.mp ne).mono fun _ w e => False.elim (w.ne' e)

theorem unchanged (p : Shift) (hm : 0 < m) (pos : 0 < rate n m) (best : Optimal n m u) :
    ∀ᶠ i in hyperfilter ℕ, p.atStep u.1 i = u.1 ∧ p.atStep u.2 i = u.2 := by
  haveI := (optimum_set (Nat.cast_nonneg _) (Nat.cast_pos.mpr hm) pos).2
  have all : ∀ᶠ i in hyperfilter ℕ, ∀ q : Optima n m,
      (p.atStep u.1 i = q.val.1 → u.1 = q.val.1) ∧
      (p.atStep u.2 i = q.val.2 → u.2 = q.val.2) :=
    eventually_all.mpr fun q => (apart p _ q.val.1).and (apart p _ q.val.2)
  filter_upwards [moved p best,all] with i good test
  have t := test ⟨_,good⟩
  exact ⟨(t.1 rfl).symm,(t.2 rfl).symm⟩

theorem algebraic_optimum (hm : 0 < m) (pos : 0 < rate n m) (best : Optimal n m u) :
    IsAlgebraic ℚ u.1 ∧ IsAlgebraic ℚ u.2 := by
  constructor
  · apply (fixed_iff _).mpr
    intro p
    have eq : ofSeq (p.atStep u.1) = ofSeq (fun _ => u.1) :=
      equal.mpr ((unchanged p hm pos best).mono fun _ e => e.1)
    exact (show ofSeq _ = _ from p.itself u.1).symm.trans eq
  apply (fixed_iff _).mpr
  intro p
  have eq : ofSeq (p.atStep u.2) = ofSeq (fun _ => u.2) :=
    equal.mpr ((unchanged p hm pos best).mono fun _ e => e.2)
  exact (show ofSeq _ = _ from p.itself u.2).symm.trans eq

theorem algebraic_table {A L : ℝ} (a : IsAlgebraic ℚ A) (l : IsAlgebraic ℚ L)
    (h : ℕ) (s : State (Capped (h+2))) :
    IsAlgebraic ℚ (value _ (game (book h A L)) s) := by
  apply (fixed_iff _).mpr
  intro p
  have sh := (p.menus A L h).solution s
  have rt : p.Shows (value _ (game (book h A L)) s)
      (fun _ => value _ (game (book h A L)) s) := by
    apply sh.congr
    filter_upwards [(p.itself A).eq (p.constant a),(p.itself L).eq (p.constant l)] with i e f
    simp only [e,f]
  exact (show ofSeq _ = _ from rt).symm

#print axioms algebraic_optimum
#print axioms algebraic_table
end
end DoubleSix.MatchRate
