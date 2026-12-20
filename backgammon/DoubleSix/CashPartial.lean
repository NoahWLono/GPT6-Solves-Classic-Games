import DoubleSix.CashPhaseTail

/-! Uniform payoff truncation with a partial initial turn. -/
namespace DoubleSix.Cash
open Filter Topology
noncomputable section
variable {S D : Type} {G : Game S} {i : Bool} {a : S → ℝ}

theorem Entry.neg_charge (G : Game S) (i : Bool) (σ : Actor S Mode) (τ : Actor S D)
    (m : ℕ) (t : Tree S) (c : Mode) (d : D) :
    Entry.charge G i σ τ ((-1:ℝ) • signed i) m t c d = -Entry.net G i σ τ m t c d := by
  have sc := run_scale G i σ τ 2 (-1) (signed i) 0 m
  rw [smul_zero] at sc
  unfold Entry.net Entry.charge paid
  rw [sc,one_scale,neg_one_mul]

namespace Witness
variable (w : Witness G i a) (f : Funds G) (τ : Actor S D)

theorem partial_error (ok : Rules G) (lo : initial ≤ w.v) (hi : ∀ s, a s ≤ 3)
    (n : ℕ) {t : Tree S} (ht : shortTree t) (c : Mode) (d : D) (h : w.possible c) :
    |Entry.expected G i w.actor τ t c d - Entry.net G i w.actor τ n t c d| ≤
      w.ratio f ^ n * (2*w.limit f) := by
  have int : Entry.Integrable G i w.actor τ t c d := by
    refine ⟨one i w.actor τ 2 abs (w.cap f) t c d,fun m => ?_⟩
    exact one_mono i w.actor τ (by norm_num) le_rfl (w.covered f τ ok le_rfl m) _ _ _
  apply le_of_tendsto ((int.net_limit.sub_const (Entry.net G i w.actor τ n t c d)).abs)
  filter_upwards [eventually_ge_atTop n] with z hz
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hz
  have pos : signed i ≤ abs := fun x => (le_abs_self _).trans_eq (abs_signed i x)
  have neg : (-1:ℝ) • signed i ≤ abs := by
    intro x
    simp only [Pi.smul_apply,smul_eq_mul,neg_one_mul]
    exact (neg_le_abs _).trans_eq (abs_signed i x)
  refine abs_le.mpr ⟨?_,w.partial_paid f τ ok lo hi pos n m ht c d h⟩
  have e := w.partial_paid f τ ok lo hi neg n m ht c d h
  rw [Entry.neg_charge,Entry.neg_charge] at e
  linarith only [e]

end Witness

namespace Board
open DoubleSix.Unlimited
open DoubleSix.Rules (rho uniform_tail rho_range)

theorem lasts (j : Bool) (s : Node) : survive (table j) 1260 s ≤ rho := by
  have b := uniform_tail 1 s.1.val _ s.1.property.1 s.1.property.2.1 (realization j 1260 s)
  rwa [pow_one] at b

def pool (j : Bool) := explicitFund rho_range.2 (lasts j)

theorem plain_bound (j : Bool) :
    (pool j).bound = 3+3*((36:ℝ)^1260 * 1260) := by
  change startBudget 1260 rho = _
  rw [startBudget,rho,sub_sub_cancel,← inv_pow,inv_div,div_one,Nat.cast_ofNat]

#print axioms Witness.partial_error
#print axioms plain_bound
end Board
end
end DoubleSix.Cash
