import DoubleSix.InfMoments
import DoubleSix.InfMaximum

/-! Exponentiating the exact decay rate in a lattice direction
gives an algebraic real. Horizontal directions use a limiting
post-Crawford price, not a maximizing positive loss base. -/
namespace DoubleSix.MatchRate
open DoubleSix.Inf DoubleSix.Exponential DoubleSix.Series DoubleSix.Boundary
open DoubleSix.Surface Real
noncomputable section

variable {t A L : ℝ} {n m : ℕ}

theorem bid_exp (a b : ℝ) (n m : ℕ) :
    exp (line a b n m) = exp a ^ n * exp (-b) ^ m := by
  rw [line,sub_eq_add_neg,← neg_mul,exp_add,mul_comm a,mul_comm (-b),exp_nat_mul,exp_nat_mul]

theorem bid_le (ok : Test A L) (n m : ℕ) :
    A^n*L^m ≤ exp (rate n m) := by
  have ap := zero_lt_one.trans ok.gain
  have validBid : family.accepts (log A) (-log L) := by
    refine Or.inr ?_
    rwa [neg_neg,exp_log ap,exp_log ok.loss]
  have le := exp_le_exp.mpr ((face validBid).price n m (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rwa [bid_exp,neg_neg,exp_log ap,exp_log ok.loss] at le

theorem best (hm : 0 < m) (pos : 0 < rate n m) :
    ∃ A L : ℝ, Test A L ∧ A^n*L^m = exp (rate n m) := by
  obtain ⟨a,b,test,eq⟩ := attained (Nat.cast_nonneg _) (Nat.cast_pos.mpr hm) pos
  exact ⟨_,_,test,(bid_exp a b n m).symm.trans (congrArg exp eq)⟩

theorem root_power (rt : Root H t) (n : ℕ) : IsAlgebraic ℚ (t^n) := by
  by_contra free
  obtain ⟨p,inc⟩ := Shift.improved free
  have eq := (p.itself _).eq ((p.itself t).pow n)
  obtain ⟨i,hi,h,rt'⟩ := (inc.and (eq.and (p.root t rt))).exists
  exact hi.ne (h.trans (congrArg (fun u => u^n) (law.unique rt' rt))).symm

theorem algebraic_rate (n m : ℕ) : IsAlgebraic ℚ (exp (rate n m)) := by
  obtain ⟨t,rt⟩ := law.exists_root.exists
  rcases Nat.eq_zero_or_pos m with rfl|hm
  · rw [Nat.cast_zero,axis rt (Nat.cast_nonneg _),mul_comm,exp_nat_mul,
      exp_log (zero_lt_one.trans_le rt.1)]
    exact root_power rt n
  have nonneg : 0 ≤ rate n m := nn family (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rcases nonneg.eq_or_lt with eq|pos
  · rw [← eq,exp_zero]
    simpa only [pow_zero] using root_power rt 0
  obtain ⟨A,L,ok,eq⟩ := best hm pos
  rw [← eq]
  exact best_algebraic n m ok (fun _ _ good => (bid_le good n m).trans_eq eq.symm)

#print axioms best
#print axioms algebraic_rate
end
end DoubleSix.MatchRate
