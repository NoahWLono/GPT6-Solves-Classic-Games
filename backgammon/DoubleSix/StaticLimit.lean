import DoubleSix.StaticStep

/-! Iterating the pass-free update from the top dominates ordinary
iteration at every depth. The convergence proof requires no continuity
of the local root selector. -/
namespace DoubleSix.PassBlock
open Full Unlimited Filter Topology Function
noncomputable section
def top : Node → ℝ := fun _ => 3
def sweep (j : Bool) (n : ℕ) := (jump j)^[n] top

theorem starts_below (j : Bool) : jump j top ≤ top := by
  let z := top ⊔ jump j top
  have le : jump j top ≤ z := le_sup_right
  have lt : top ≤ z := le_sup_left
  have u : jump j top ≤ F j z :=
    (frozen j top).le.trans ((both j lt le).trans (diagonal j z).le)
  apply le_trans le
  refine Dance.violations (j:=j) ?_ (fun s _ => ⟨by norm_num [top],Dance.ceiling j top le_rfl s⟩)
  intro s bad
  have k : top s < jump j top s := (lt_max_iff.mp bad).resolve_left (lt_irrefl _)
  exact (max_eq_right k.le).le.trans (u s)

theorem drops (j : Bool) : Antitone (sweep j) :=
  (jump_mono j).antitone_iterate_of_map_le (starts_below j)

theorem advance (j : Bool) (n : ℕ) : sweep j (n+1) = jump j (sweep j n) :=
  iterate_succ_apply' _ _ _

theorem better (j : Bool) (n : ℕ) : sweep j n ≤ (F j)^[n] top := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    have d := drops j (Nat.le_succ n)
    rw [advance] at d ⊢
    rw [iterate_succ_apply']
    exact (dominance j d).trans (monotone j ih)

variable {j : Bool} (v : Cash.Board.Solution j)

theorem greatest_post {x : Node → ℝ} (h : x ≤ jump j x) : x ≤ v.high :=
  h.trans (Dance.topmost v _ (Dance.post_cap (above j h)) (above j h))

theorem computes : jump j v.high = v.high := by
  have p := below j (show F j v.high=v.high from v.greatest.1).ge
  exact le_antisymm (greatest_post v (jump_mono j p)) p

theorem greatest_solution :
    IsGreatest {x : Node → ℝ | x ≤ jump j x} v.high :=
  ⟨(computes v).ge,fun _ h => greatest_post v h⟩

theorem encloses (n : ℕ) : v.high ≤ sweep j n := by
  induction n with
  | zero => exact Dance.hi_box v
  | succ n ih =>
    rw [advance]
    exact (computes v).ge.trans (jump_mono j ih)

theorem converges : Tendsto (sweep j) atTop (𝓝 v.high) := by
  obtain ⟨a,b,e⟩ := normalized_extrema j
  have box := fun s => abs_le.mp (Cash.Board.box v.greatest.1 s)
  have g : b = v.high := le_antisymm (v.greatest.2 e.highEq)
    (e.covers _ (fun s => (box s).1) (fun s => (box s).2) v.greatest.1).2
  have k := e.upper
  rw [g] at k
  apply tendsto_pi_nhds.mpr
  intro s
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pi_nhds.mp k s) (fun n => encloses v n s) (fun n => better j n s)

#print axioms starts_below
#print axioms better
#print axioms greatest_solution
#print axioms converges
end
end DoubleSix.PassBlock
