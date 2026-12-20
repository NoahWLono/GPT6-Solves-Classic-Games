import DoubleSix.TiltGame
import DoubleSix.Germ

/-! One fixed tree for all multipliers r. Apply r only to completed
losses, since the continuation is already in the new units. -/
namespace DoubleSix.Tilt
open DoubleSix.Full DoubleSix.Rules DoubleSix.Arena DoubleSix.Unlimited
open DoubleSix.Executable (terms)
open DoubleSix.Bear (rolls mass sum_mono)
open Filter Topology Function

abbrev Vector := Node → ℝ
noncomputable abbrev basic := terms (unitRoll false)

noncomputable def cash (r : ℝ) (x : Vector) {s : Node} {d : Roll}
    (l : Leaf (layout Rights) s d) : ℝ :=
  l.target.elim (fun z => if s.2.1 then r*z else z) x

noncomputable def action (r : ℝ) (x : Vector) (s : Node) (d : Roll) :=
  fold (cash r x) (choices basic s s.2.2 d)
noncomputable def rolled (r : ℝ) (x : Vector) (s : Node) :=
  (rolls.map (action r x s)).sum / 36

def toss (d : Roll) : Node := (initial,decide (d.1 < d.2),none)
noncomputable def opening (r : ℝ) (x : Vector) :=
  (Cube.opening.map fun d => action r x (toss d) d).sum / 30

noncomputable def update (r : ℝ) (x : Vector) (s : Node) :=
  if mayOffer s then
    if s.2.1 then min (rolled r x s) (max (-r) (2 * rolled r x (afterTake s)))
    else max (rolled r x s) (min 1 (2 * rolled r x (afterTake s)))
  else rolled r x s

variable {r : ℝ} {x y : Vector} {s : Node} {d : Roll}

theorem action_mono (r : ℝ) (le : x ≤ y) (s : Node) (d : Roll) :
    action r x s d ≤ action r y s d := by
  apply monotone_fold
  intro l
  unfold cash
  cases l.target
  · exact le_rfl
  exact le _

theorem opening_mono (r : ℝ) : Monotone (opening r) := by
  intro x y le
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact sum_mono _ _ _ fun _ _ => action_mono r le _ _

theorem rolled_mono (r : ℝ) : Monotone (rolled r) := by
  intro x y le s
  refine div_le_div_of_nonneg_right ?_ (by norm_num)
  exact sum_mono _ _ _ fun _ _ => action_mono r le _ _

theorem update_mono (r : ℝ) : Monotone (update r) := by
  intro x y le s
  have ord := rolled_mono r le
  have b := mul_le_mul_of_nonneg_left (ord (afterTake s)) (by norm_num : (0:ℝ) ≤ 2)
  unfold update
  split
  · split
    · exact min_le_min (ord s) (max_le_max le_rfl b)
    exact max_le_max (ord s) (min_le_min le_rfl b)
  exact ord s

theorem continuous_option (r : ℝ) (a : Choice (Leaf (layout Rights) s d)) :
    Continuous (fun x => fold (cash r x) a) := by
  induction a with
  | leaf z =>
    simp only [fold,cash]
    cases z.target
    · exact continuous_const
    exact continuous_apply _
  | high _ _ l u => exact l.max u
  | low _ _ l u => exact l.min u

theorem continuous_list {X : Type} (l : List X) (a : Vector → X → ℝ)
    (each : ∀ d, Continuous fun x => a x d) :
    Continuous fun x => (l.map (a x)).sum := by
  induction l with
  | nil => exact continuous_const
  | cons d l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (each d).add ih

theorem continuous_opening (r : ℝ) : Continuous (opening r) :=
  (continuous_list Cube.opening (fun x d => action r x (toss d) d)
    (fun _ => continuous_option _ _)).div_const _

theorem continuous_rolled (r : ℝ) (s : Node) : Continuous (fun x => rolled r x s) :=
  (continuous_list rolls (fun x d => action r x s d)
    (fun _ => continuous_option _ _)).div_const _

theorem continuous_update (r : ℝ) : Continuous (update r) := by
  apply continuous_pi
  intro s
  have a := continuous_rolled r s
  have b := continuous_rolled r (afterTake s)
  unfold update
  by_cases offer : mayOffer s
  · simp only [offer,if_true]
    by_cases p : s.2.1 = true
    · simp only [p,if_true]
      exact a.min (continuous_const.max (continuous_const.mul b))
    simp only [p,if_false]
    exact a.max (continuous_const.min (continuous_const.mul b))
  simp only [offer,if_false]
  exact a

theorem terminal_cash (r : ℝ) (x : Vector) (s : Node) (d : Roll)
    (t : Plays s d) (endgame : finished t.val.2.swap) :
    cash r x (next basic s s.2.2 d t) =
      reward r s.2.1 (Cube.factor t.val.2.2 false Cube.center) := by
  simp only [cash,next,dif_pos endgame,Sum.elim_inl,basic,terms,unitRoll,Cube.ordinary,reward]
  split_ifs <;> norm_num

#print axioms continuous_update
end DoubleSix.Tilt
