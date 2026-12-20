import DoubleSix.BarSweep

/-! One player's on-bar prices are sufficient data between sweeps.
A certificate satisfying just the reduced lower inequalities bounds the
entire reconstructed vector. -/
namespace DoubleSix.BarRank
open Full Unlimited PassBlock Filter Topology Function
noncomputable section
instance (s : Node) : Decidable (seed s) := by unfold seed;infer_instance
abbrev Key := {s : Node // seed s}
abbrev Seeds := Key → ℝ

def keep (x : Node → ℝ) (k : Key) := x k.val
def load (z : Seeds) (s : Node) := if h : seed s then z ⟨s,h⟩ else 3
def recover (j : Bool) (z : Seeds) := run j (load z)
def renew (j : Bool) (z : Seeds) := keep (recover j z)

theorem keep_mono : Monotone keep := fun _ _ h k => h k.val
theorem recover_mono (j : Bool) : Monotone (recover j) := by
  intro a b h
  apply increasing j
  intro s
  unfold load
  split
  · exact h _
  exact le_rfl

theorem restores (j : Bool) (x : Node → ℝ) : recover j (keep x) = run j x := by
  apply uses_seeds
  intro t h
  simp [load,h,keep]

theorem again (j : Bool) (z : Seeds) : recover j (renew j z) = run j (recover j z) :=
  restores j (recover j z)

theorem small (j : Bool) (n : ℕ) : (renew j)^[n] (fun _ => 3) = keep (prices j n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply',ih,next,renew,restores]

theorem resume (j : Bool) (n : ℕ) :
    recover j ((renew j)^[n] (fun _ => 3)) = prices j (n+1) := by
  rw [small,restores,next]

variable {j : Bool} (v : Cash.Board.Solution j)
theorem restores_high : recover j (keep v.high) = v.high :=
  (restores j v.high).trans (fixed v)

theorem one_table :
    let z := recover j (keep v.high)
    z=v.high ∧ Mirror.reverse z=v.low :=
  ⟨restores_high v,(congrArg Mirror.reverse (restores_high v)).trans (Dance.names v)⟩

theorem witness {z : Seeds} (h : z ≤ renew j z) :
    recover j z ≤ v.high ∧ z ≤ keep v.high := by
  have a := ((recover_mono j) h).trans_eq (again j z)
  have b := (maximal v).2 a
  exact ⟨b,h.trans (keep_mono b)⟩

theorem target : IsGreatest {z | z ≤ renew j z} (keep v.high) :=
  ⟨(congrArg keep (restores_high v)).ge,fun _ h => (witness v h).2⟩

theorem limit : Tendsto (fun n => (renew j)^[n] (fun _ => 3)) atTop (𝓝 (keep v.high)) := by
  simp only [small]
  exact tendsto_pi_nhds.mpr (fun s => tendsto_pi_nhds.mp (reaches v) s.val)

#print axioms resume
#print axioms one_table
#print axioms witness
#print axioms limit
end
end DoubleSix.BarRank
