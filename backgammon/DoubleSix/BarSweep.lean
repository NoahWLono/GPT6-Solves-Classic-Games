import DoubleSix.BarDepend

/-! One pip-ordered run tightens every synchronous upper bound. The two
limits are identical. The other extremum follows by exchanging names. -/
namespace DoubleSix.BarRank
open Full Unlimited PassBlock Filter Topology Function
noncomputable section

def run (j : Bool) := RankSweep.sweep rank (jump j)
def prices (j : Bool) (n : ℕ) := (run j)^[n] top

theorem uses_seeds (j : Bool) {x y : Node → ℝ} (h : ∀ t, seed t → x t=y t) : run j x=run j y := by
  have a : RankSweep.stage rank (jump j) x = RankSweep.stage rank (jump j) y := by
    funext z s
    apply jump_reads
    intro t k
    unfold RankSweep.pick
    split
    · exact rfl
    next u => exact h t ((k.resolve_left u).2)
  have w := RankSweep.equation rank (jump j) y
  rw [← a] at w
  exact le_antisymm (RankSweep.from_above rank (jump_mono j) w.ge)
    (RankSweep.from_below rank (jump_mono j) w.le)

theorem increasing (j : Bool) : Monotone (run j) := RankSweep.monotone rank (jump_mono j)

theorem initial (j : Bool) : run j top ≤ top :=
  (RankSweep.improve rank (jump_mono j) (starts_below j)).trans (starts_below j)

theorem descending (j : Bool) : Antitone (prices j) :=
  (increasing j).antitone_iterate_of_map_le (initial j)

theorem next (j : Bool) (n : ℕ) : prices j (n+1) = run j (prices j n) :=
  iterate_succ_apply' _ _ _

theorem tighter (j : Bool) (n : ℕ) : prices j n ≤ sweep j n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have h := drops j (Nat.le_succ n)
    rw [advance] at h
    rw [next,advance]
    exact ((increasing j) ih).trans (RankSweep.improve rank (jump_mono j) h)

variable {j : Bool} (v : Cash.Board.Solution j)
theorem fixed : run j v.high = v.high := (RankSweep.fixed rank (jump_mono j)).mpr (computes v)

theorem maximal : IsGreatest {x | x ≤ run j x} v.high := by
  refine ⟨(fixed v).ge,?_⟩
  intro x h
  exact le_trans h (greatest_post v (RankSweep.post rank (jump_mono j) h))

theorem bracket (n : ℕ) : v.high ≤ prices j n := by
  induction n with
  | zero => exact Dance.hi_box v
  | succ n ih =>
    rw [next]
    exact (fixed v).ge.trans (increasing j ih)

theorem reaches : Tendsto (prices j) atTop (𝓝 v.high) := by
  apply tendsto_pi_nhds.mpr
  intro s
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pi_nhds.mp (converges v) s) (fun n => bracket v n s) (fun n => tighter j n s)

theorem both (n : ℕ) :
    Mirror.reverse (prices j n) ≤ v.low ∧ v.low ≤ v.high ∧ v.high ≤ prices j n :=
  ⟨(Dance.reverse_order (bracket v n)).trans_eq (Dance.names v),v.order,bracket v n⟩

#print axioms uses_seeds
#print axioms tighter
#print axioms maximal
#print axioms reaches
#print axioms both
end
end DoubleSix.BarRank
