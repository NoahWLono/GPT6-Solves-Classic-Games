import DoubleSix.CashParity
import DoubleSix.CashTruncate

/-! Probability and signed expected winnings on the actual history
model. Termination holds without either player's safety assumption. -/
namespace DoubleSix.Cash
open Filter Topology
noncomputable section
variable {S C D : Type} (G : Game S) (i : Bool) (σ : Actor S C) (τ : Actor S D)

theorem mass_decreases : Antitone (mass G i σ τ) := by
  have unit : run G i σ τ 1 0 1 1 ≤ 1 := (run_mono G i σ τ zero_le_one
    (fun _ => zero_le_one) le_rfl 1).trans (total _).le
  intro m n le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le le
  unfold mass alive
  rw [run_comp]
  exact run_mono G i σ τ zero_le_one le_rfl (run_upper G i σ τ zero_le_one unit k) _

namespace Board
open DoubleSix.Unlimited
open DoubleSix.Rules (rho uniform_tail)

theorem tail (j : Bool) (σ : Actor Node C) (τ : Actor Node D) (i : Bool) (k : ℕ)
    (s : Node) (c : C) (d : D) :
    mass (table j) i σ τ (1260*k) s c d ≤ rho^k :=
  (mass_bound _ s c d).trans
    (uniform_tail k _ _ s.1.property.1 s.1.property.2.1 (realization j _ s))

theorem stopped (j : Bool) (σ : Actor Node C) (τ : Actor Node D) (i : Bool)
    (s : Node) (c : C) (d : D) :
    Tendsto (fun n => mass (table j) i σ τ n s c d) atTop (𝓝 0) := by
  have h := DoubleSix.Rules.almost_sure s.1.property.1 s.1.property.2.1 _
    (fun k => realization j (1260*k) s)
  apply tendsto_order.2
  constructor
  · intro a p
    exact Eventually.of_forall fun n => p.trans_le (mass_pos n s c d)
  intro a p
  obtain ⟨k,r⟩ := (h.eventually (gt_mem_nhds p)).exists
  filter_upwards [eventually_ge_atTop (1260*k)] with n le
  exact ((mass_decreases _ _ _ _ le s c d).trans (mass_bound _ s c d)).trans_lt r

theorem paid_out (j : Bool) (σ : Actor Node C) (τ : Actor Node D) (i : Bool)
    (s : Node) (c : C) (d : D) :
    Tendsto (fun n => run (table j) i σ τ 1 1 0 n s c d) atTop (𝓝 1) := by
  have h := tendsto_const_nhds (x:=(1:ℝ)) |>.sub (stopped j σ τ i s c d)
  rw [sub_zero] at h
  apply h.congr
  intro n
  have m := congrFun (congrFun (congrFun
    (total (G:=table j) (i:=i) (σ:=σ) (τ:=τ) n) s) c) d
  rw [split] at m
  exact sub_eq_of_eq_add m.symm

theorem against_safe (j : Bool) (σ : Actor Node C) (i : Bool)
    (s : Node) (c : C) (r : ℝ) :
    Security (table j) i σ s c r ↔ Safe (table j) i σ s c ∧
      ∀ {E : Type} (η : Actor Node E) (e : E), Safe (table j) (!i) η s e →
        r ≤ expected (table j) i σ η s c e :=
  protected_iff (certificate j)

#print axioms paid_out
#print axioms against_safe
end Board
end
end DoubleSix.Cash
